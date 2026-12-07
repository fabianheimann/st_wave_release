"""
Unfitted space-time FEM for the first-order (velocity / density) form of the
wave equation on a moving domain,

    D_t u + grad(rho) = f,      D_t rho + div(u) = g      in Q = U_t Omega(t) x {t},

with the material derivative D_t = d_t + w . grad, w = domain velocity
(cf. Burman/Frei/Heimann/Reichle, "Unfitted space-time methods for the first-order wave
system on moving domains").
Combining U = (u, rho) this is D_t U + A U = F with the skew-symmetric coupling
A = [[0, grad], [div, 0]]; each component is a convection-type PDE.

Discretisation:
  * tensor-product space-time FE spaces  (DG in time, H1-conforming in space),
    here  (tfe x VectorH1)  x  (tfe x H1)  for (u, rho)
  * discrete geometry, selected by `geometry`:
      'p1'             spatially piecewise linear (P1) interpolation of the level set,
                       temporally of order k_lset, NO mesh deformation (the setting of the
                       numerical analysis; geometry error O(h^2))
      'isoparametric'  P1 level set + isoparametric space-time mesh deformation
                       (LevelSetMeshAdaptation_Spacetime, Heimann/Lehrenfeld/Preuss 2023)
  * upwind-in-time coupling of slabs via  (U_+, V_+)_{Omega(t_{n-1})}
  * direct (facet patch) ghost penalty  h^{-1} gamma ( [U], [V] )_{patch}
plus a Nitsche-type weak imposition of the boundary condition on the unfitted
boundary  d Omega^h(t):

  bc = 'rho' :  rho = rho_D          ->  - (rho - rho_D, v.n) + gamma_N (rho - rho_D, q)
  bc = 'un'  :  u.n = u_D.n          ->  + ((u - u_D).n, v.n) - ((u - u_D).n, q)

Both terms are consistent and, tested with V = U, exactly cancel the boundary
term (rho, u.n)_{dOmega} of the skew coupling and leave a dissipative penalty
(gamma_N=1 corresponds to the upwind numerical flux with the mirror state).

Boundary datum on the discrete (surrogate) boundary, selected by `datum` (bc='rho'):
  'exact'     rho_D^h = trace of the (extended) exact solution rho^e on d Omega^h(t)
              (Assumption "extended solution and datum" of the paper holds exactly)
  'physical'  rho_D^h = rho_D(p(x)) with p(x) the closest point on the exact boundary;
              for the manufactured solutions rho_D = 0 (pressure release), so rho_D^h = 0.
              Commits an O(h^2) error on the P1 geometry.
  'bvc'       boundary value correction / shifted boundary (Burman/Hansbo/Larson 2018,
              Song et al. 2018): rho_D^h = rho_D(p(x)) - (p(x)-x) . grad rho_h(x), i.e.
              the Nitsche term acts on the Taylor extrapolation rho_h + (p-x).grad rho_h
              of the discrete solution to the exact boundary. Datum accurate to O(h^4).
  'bvc2'      as 'bvc' with the second-order Taylor term  1/2 (p-x)^T D^2 rho_h (p-x).
              Datum accurate to O(h^6).
"""
from ngsolve import *
from xfem import *
from math import pi, factorial
from ngsolve.meshes import *
from xfem.lset_spacetime import *

ngsglobals.msg_level = 0

# first root of J_0
J01 = 2.404825557695773


def BesselJ0(z2, nterms=25):
    """J_0 as truncated power series in z^2 (exact to machine precision for |z| < ~6)."""
    res = CF(0.)
    for k in range(nterms):
        res = res + ((-1) ** k / factorial(k) ** 2) * (z2 / 4) ** k
    return res


class P1LevelSet:
    """
    Space-time level set approximation that is piecewise linear in space (nodal
    interpolation at the temporal nodes) and of order `order_time` in time, without
    any mesh deformation. Mimics the interface of LevelSetMeshAdaptation_Spacetime
    (levelsetp1[INTERVAL/BOTTOM/TOP], deformation[...] = None) so that the same
    integrators can be used for both discrete geometries.
    """

    def __init__(self, mesh, order_time=1):
        self.mesh = mesh
        self.v_p1 = H1(mesh, order=1)
        self.node = GridFunction(self.v_p1)
        self.ndof_node = self.v_p1.ndof
        self.tfe = ScalarTimeFE(order_time)
        self.st_fes = SpaceTimeFESpace(self.v_p1, self.tfe)
        self.lset_p1 = GridFunction(self.st_fes)
        self.lset_p1_top = CreateTimeRestrictedGF(self.lset_p1, 1.0)
        self.lset_p1_bottom = CreateTimeRestrictedGF(self.lset_p1, 0.0)
        self.levelsetp1 = {INTERVAL: self.lset_p1, BOTTOM: self.lset_p1_bottom, TOP: self.lset_p1_top}
        self.deformation = {INTERVAL: None, BOTTOM: None, TOP: None}
        self.deform = None

    def CalcDeformation(self, levelset):
        for i, ti in enumerate(self.st_fes.TimeFE_nodes()):
            InterpolateToP1(fix_tref(levelset, ti), self.node)
            self.lset_p1.vec[i * self.ndof_node:(i + 1) * self.ndof_node].data = self.node.vec
        RestrictGFInTime(spacetime_gf=self.lset_p1, reference_time=0.0, space_gf=self.lset_p1_bottom)
        RestrictGFInTime(spacetime_gf=self.lset_p1, reference_time=1.0, space_gf=self.lset_p1_top)

    def ProjectOnUpdate(self, gfs):
        pass


def SolveWave(i_t=2, i_s=2, k_t=2, k_s=2, k_lset=None,
              geom='moving_circle', sol='cos', bc='rho',
              geometry='isoparametric', datum='exact',
              gamma=0.05, gamma_N=1.0, tend=0.75, omega=pi,
              struct_mesh=1, use_smooth_blend=False,
              n_threads=4, solver="umfpack", vtk=False, verbose=True, hook=None):
    """
    NOTE: solver="pardiso" produced a silently wrong solution (relative residual 1e5) in one
    slab of the k=2, level-5 run on the P1 geometry; umfpack solves the same system to
    machine precision. All results are computed with umfpack and the residual is monitored.

    Returns a dict with L2 errors at the final time (rho, u, total), the
    L2(L2) space-time error, the L2 error of rho on the lateral discrete boundary
    and min/max nonzeros of the system matrix.

    geom : 'circle' (fixed disc), 'moving_circle' (translating disc, 2D),
           'moving_sphere' (translating and pulsating sphere, 3D)
    """
    SetNumThreads(n_threads)
    if k_lset is None:
        k_lset = max(k_t, k_s)

    n_steps = 2 ** i_t
    space_refs = i_s

    lset_order_time = k_lset
    lset_order_space = k_lset
    time_order = 2 * max(k_t, k_lset) + 2

    tstart = 0.
    delta_t = (tend - tstart) / n_steps
    told = Parameter(tstart)
    t = told + delta_t * tref

    # ------------------------------------------------------------------
    # Geometry: ball of radius R(t), centre c(t), embedded in a box
    # ------------------------------------------------------------------
    R0 = 0.5
    if geom == 'circle':
        D = 2
        box = ((-0.6, 0.6), (-0.6, 0.6))
        c = CF((0., 0.))
        R = CF(R0)
    elif geom == 'moving_circle':
        D = 2
        box = ((-0.6, 0.6), (-1., 1.))
        shift = (1 / pi) * sin(2 * pi * t)          # rigid translation in y
        c = CF((0., shift))
        R = CF(R0)
    elif geom == 'moving_sphere':
        D = 3
        box = ((-0.6, 0.6), (-0.6, 0.6), (-1., 1.))
        shift = (1 / pi) * sin(2 * pi * t)          # rigid translation in z
        c = CF((0., 0., shift))
        R = R0 + 0.05 * sin(2 * pi * t)             # pulsating radius: div w != 0
    else:
        raise Exception("unknown geom " + geom)

    X = CF((x, y)) if D == 2 else CF((x, y, z))
    xr = X - c
    r = sqrt(InnerProduct(xr, xr))
    levelset = r - R
    # domain velocity: the boundary r = R(t) moves with w = c' + (R'/R)(x - c)
    w = CF(tuple(c[i].Diff(t) for i in range(D))) + (R.Diff(t) / R) * xr

    # ------------------------------------------------------------------
    # Exact solution: rho = phi(s) cos(omega t), s = r / R(t), u = -(1/omega) grad(phi) sin(omega t)
    #   D_t s = 0, so D_t rho = -omega phi sin(omega t); f = D_t u + grad rho (= 0 for rigid motion),
    #   g = D_t rho + div u = -(omega^2 phi + Lap phi) sin(omega t) / omega (constant R)
    #   'bessel' : phi = J0(j01 s), omega = j01 / R  -> also g = 0 (true eigenmode, rho|_{r=R}=0)
    #   'cos'    : phi = cos(pi s / 2)  smooth at r=0, rho|_{r=R} = 0
    #   'sin'    : phi = sin(pi s)      rho|_{r=R} = 0 but *not smooth* at r = 0 (cone)
    # ------------------------------------------------------------------
    s2 = InnerProduct(xr, xr) / R ** 2
    if sol == 'bessel':
        omega = J01 / R0
        phi = BesselJ0(J01 ** 2 * s2)
    elif sol == 'cos':
        phi = cos(pi * sqrt(s2) / 2)
    elif sol == 'sin':
        phi = sin(pi * sqrt(s2))
    else:
        raise Exception("unknown sol " + sol)

    rho_ex = phi * cos(omega * t)
    coords = (x, y, z)[:D]
    u_ex = CF(tuple(-1 / omega * phi.Diff(xi) * sin(omega * t) for xi in coords))

    def Dt_ex(zz):     # material derivative of a (scalar) exact-solution expression
        return zz.Diff(t) + sum(w[i] * zz.Diff(coords[i]) for i in range(D))

    coeff_f = CF(tuple(Dt_ex(u_ex[i]) + rho_ex.Diff(coords[i]) for i in range(D))).Compile()
    coeff_g = (Dt_ex(rho_ex) + sum(u_ex[i].Diff(coords[i]) for i in range(D))).Compile()

    # ------------------------------------------------------------------
    # Mesh
    # ------------------------------------------------------------------
    nel = 2 ** (space_refs + 1)
    if D == 2:
        (xmin, xmax), (ymin, ymax) = box
        if struct_mesh == 1:
            mesh = MakeStructured2DMesh(quads=False, nx=nel, ny=nel,
                                        mapping=lambda x, y: ((xmax - xmin) * x + xmin, (ymax - ymin) * y + ymin))
        else:
            from netgen.geom2d import SplineGeometry
            geo = SplineGeometry()
            geo.AddRectangle([xmin, ymin], [xmax, ymax])
            mesh = Mesh(geo.GenerateMesh(maxh=0.5 * 0.5 ** space_refs, quad_dominated=False))
    else:
        (xmin, xmax), (ymin, ymax), (zmin, zmax) = box
        mesh = MakeStructured3DMesh(hexes=False, nx=nel, ny=nel, nz=nel,
                                    mapping=lambda x, y, z: ((xmax - xmin) * x + xmin, (ymax - ymin) * y + ymin,
                                                             (zmax - zmin) * z + zmin))

    if verbose:
        print(f"geom={geom}, sol={sol}, bc={bc}, geometry={geometry}, datum={datum}, k_t={k_t}, k_s={k_s}, "
              f"k_lset={k_lset}, n_steps={n_steps}, nx={nel}, gamma={gamma}, gamma_N={gamma_N}")

    # ------------------------------------------------------------------
    # Spaces: (tfe x VectorH1) x (tfe x H1)
    # ------------------------------------------------------------------
    V = VectorH1(mesh, order=k_s, dgjumps=True)
    Q = H1(mesh, order=k_s, dgjumps=True)
    tfe = ScalarTimeFE(k_t)
    st_V = tfe * V
    st_Q = tfe * Q
    st_fes = st_V * st_Q

    # ------------------------------------------------------------------
    # discrete geometry
    # ------------------------------------------------------------------
    if geometry == 'isoparametric':
        sb = LevelSet_SmoothBlending(BLEND_FIXED_WIDTH, {"lset": levelset, "order": 2, "width": 0.3})
        lsetadap = LevelSetMeshAdaptation_Spacetime(mesh, order_space=lset_order_space,
                                                    order_time=lset_order_time, threshold=0.5,
                                                    smooth_blend=sb.CF if use_smooth_blend else None)
    elif geometry == 'p1':
        lsetadap = P1LevelSet(mesh, order_time=lset_order_time)
    else:
        raise Exception("unknown geometry " + geometry)
    deform = lsetadap.deformation

    gfu = GridFunction(st_fes)
    gf_u, gf_rho = gfu.components
    u_last = CreateTimeRestrictedGF(gf_u, 1)
    rho_last = CreateTimeRestrictedGF(gf_rho, 1)
    # L2 copies of the upper traces (get projected onto the new deformation by lsetadap)
    u_last_l2 = GridFunction(VectorL2(mesh, order=k_s))
    rho_last_l2 = GridFunction(L2(mesh, order=k_s))

    (u, rho), (v, q) = st_fes.TnT()
    h = specialcf.mesh_size

    ba_facets = BitArray(mesh.nfacet)
    ci = CutInfo(mesh, time_order=0)

    lset_p1 = lsetadap.levelsetp1
    dQ = delta_t * dCut(lset_p1[INTERVAL], NEG, time_order=time_order,
                        deformation=deform[INTERVAL],
                        definedonelements=ci.GetElementsOfType(HASNEG))
    dQ_partialS = delta_t * dCut(lset_p1[INTERVAL], IF, time_order=time_order,
                                 deformation=deform[INTERVAL],
                                 definedonelements=ci.GetElementsOfType(IF))
    dOmold = dCut(lset_p1[BOTTOM], NEG, deformation=deform[BOTTOM],
                  definedonelements=ci.GetElementsOfType(HASNEG), tref=0)
    dOmnew = dCut(lset_p1[TOP], NEG, deformation=deform[TOP],
                  definedonelements=ci.GetElementsOfType(HASNEG), tref=1, order=2 * k_s)
    dQ_err = delta_t * dCut(lset_p1[INTERVAL], NEG, time_order=time_order,
                            deformation=deform[INTERVAL],
                            definedonelements=ci.GetElementsOfType(HASNEG), order=2 * k_s)
    dQ_partialS_err = delta_t * dCut(lset_p1[INTERVAL], IF, time_order=time_order,
                                     deformation=deform[INTERVAL],
                                     definedonelements=ci.GetElementsOfType(IF), order=2 * k_s)
    dw = delta_t * dFacetPatch(definedonelements=ba_facets, time_order=time_order,
                               deformation=deform[INTERVAL])

    # outer unit normal of the discrete geometry
    n = grad(lset_p1[INTERVAL]) / Norm(grad(lset_p1[INTERVAL]))

    def dt(zz):
        return 1.0 / delta_t * dtref(zz)

    # material derivatives on the moving (possibly deformed) space-time mesh
    if deform[INTERVAL] is not None:
        def Dt_s(zz):     # scalar
            return dt(zz) - InnerProduct(dt(lsetadap.deform), grad(zz)) + InnerProduct(w, grad(zz))

        def Dt_v(zz):     # vector: grad(z) is the Jacobian, grad(z)*a = (a . grad) z
            return dt(zz) - grad(zz) * dt(lsetadap.deform) + grad(zz) * w
    else:
        def Dt_s(zz):
            return dt(zz) + InnerProduct(w, grad(zz))

        def Dt_v(zz):
            return dt(zz) + grad(zz) * w

    def div_(zz):
        return sum(grad(zz)[i, i] for i in range(D))

    a = RestrictedBilinearForm(st_fes, "a", check_unused=False,
                               element_restriction=ci.GetElementsOfType(HASNEG),
                               facet_restriction=ba_facets)
    f = LinearForm(st_fes)

    # transport part (two convection-type equations)
    a += (InnerProduct(Dt_v(u), v) + Dt_s(rho) * q) * dQ
    # skew-symmetric coupling  (A U, V)
    a += (InnerProduct(grad(rho), v) + div_(u) * q) * dQ
    # Nitsche / upwind-flux boundary terms
    if bc == 'rho':
        # p(x) - x for the exact level set (a signed distance function here)
        dvec = -levelset * grad_ex(levelset, coords) / InnerProduct(grad_ex(levelset, coords), grad_ex(levelset, coords))
        if datum == 'exact':
            rho_h_bnd, rho_D = rho, rho_ex
        elif datum == 'physical':
            rho_h_bnd, rho_D = rho, CF(0.)
        elif datum == 'bvc':
            rho_h_bnd, rho_D = rho + InnerProduct(dvec, grad(rho)), CF(0.)
        elif datum == 'bvc2':
            hess = rho.Operator("hesse")
            rho_h_bnd = rho + InnerProduct(dvec, grad(rho)) + 0.5 * InnerProduct(dvec, hess * dvec)
            rho_D = CF(0.)
        else:
            raise Exception("unknown datum " + datum)
        a += (-rho_h_bnd * InnerProduct(v, n) + gamma_N * rho_h_bnd * q) * dQ_partialS
        f += (-rho_D * InnerProduct(v, n) + gamma_N * rho_D * q) * dQ_partialS
    elif bc == 'un':
        a += (gamma_N * InnerProduct(u, n) * InnerProduct(v, n) - InnerProduct(u, n) * q) * dQ_partialS
        f += (gamma_N * InnerProduct(u_ex, n) * InnerProduct(v, n) - InnerProduct(u_ex, n) * q) * dQ_partialS
    else:
        raise Exception("unknown bc " + bc)
    # upwind in time
    a += (InnerProduct(u, v) + rho * q) * dOmold
    f += (InnerProduct(u_last_l2, v) + rho_last_l2 * q) * dOmold
    # ghost penalty (direct / facet patch version)
    a += h ** (-1) * gamma * (InnerProduct(u - u.Other(), v - v.Other())
                              + (rho - rho.Other()) * (q - q.Other())) * dw
    # sources
    f += (InnerProduct(coeff_f, v) + coeff_g * q) * dQ

    # initial data
    u_last_l2.Set(fix_tref(u_ex, 0))
    rho_last_l2.Set(fix_tref(rho_ex, 0))
    lsetadap.ProjectOnUpdate([u_last_l2, rho_last_l2])
    # NOTE: the deformation is computed once per slab, inside the time loop (as in the ngsxfem
    # demos). A second CalcDeformation call at t = 0 would re-project the initial data with the
    # wrong pair of deformations (top of the first slab instead of the identity).

    if vtk:
        import os
        os.makedirs("vtkout", exist_ok=True)
        vtk_out = VTKOutput(mesh, coefs=[rho_last, u_last, fix_tref(rho_ex, 1), fix_tref(u_ex, 1),
                                         lset_p1[TOP]],
                            names=["rho", "u", "rho_ex", "u_ex", "lset"],
                            filename="vtkout/wave_" + geom + "_" + sol, subdivision=2, order=1)

    l2l2_sum = 0.
    bnd_sum = 0.
    minnze = maxnze = None
    res_max = 0.
    resvec = f.vec.CreateVector()
    res = {}
    while tend - told.Get() > delta_t / 2:
        lsetadap.CalcDeformation(levelset)

        tmp = ngsxfemglobals.do_naive_timeint
        ngsxfemglobals.do_naive_timeint = False
        ci.Update(lset_p1[INTERVAL], time_order=0)
        ngsxfemglobals.do_naive_timeint = tmp

        ba_facets[:] = GetFacetsWithNeighborTypes(mesh, a=ci.GetElementsOfType(HASNEG),
                                                  b=ci.GetElementsOfType(HASNEG))
        active_dofs = GetDofsOfElements(st_fes, ci.GetElementsOfType(HASNEG))

        with TaskManager():
            a.Assemble(reallocate=True)
            f.Assemble()
            inv = a.mat.Inverse(active_dofs, inverse=solver)
            gfu.vec.data = inv * f.vec
            del inv
            # residual check: sparse direct solvers can fail silently (observed with pardiso)
            resvec.data = a.mat * gfu.vec - f.vec
            rel_res = Norm(resvec) / max(Norm(f.vec), 1e-300)
            res_max = max(res_max, rel_res)
            if rel_res > 1e-8:
                print(f"\nWARNING: relative residual {rel_res:.2e} in slab starting at t = {told.Get():.5f}")

        if hook is not None:
            hook(locals())
        # upper traces -> initial data of next slab
        RestrictGFInTime(spacetime_gf=gf_u, reference_time=1.0, space_gf=u_last)
        RestrictGFInTime(spacetime_gf=gf_rho, reference_time=1.0, space_gf=rho_last)
        u_last_l2.Set(u_last)
        rho_last_l2.Set(rho_last)
        if vtk:
            vtk_out.Do(time=told.Get() + delta_t)

        # errors
        err_rho = sqrt(Integrate((rho_ex - rho_last) ** 2 * dOmnew, mesh))
        err_u = sqrt(Integrate(InnerProduct(u_ex - u_last, u_ex - u_last) * dOmnew, mesh))
        l2l2_sum += Integrate(((rho_ex - gf_rho) ** 2 + InnerProduct(u_ex - gf_u, u_ex - gf_u)) * dQ_err, mesh)
        bnd_sum += Integrate((rho_ex - gf_rho) ** 2 * dQ_partialS_err, mesh)
        cnt = a.mat.nze
        minnze = cnt if minnze is None else min(minnze, cnt)
        maxnze = cnt if maxnze is None else max(maxnze, cnt)

        told.Set(told.Get() + delta_t)
        if verbose:
            print("\rt = {0:8.5f}, L2 err rho = {1:10.4e}, L2 err u = {2:10.4e}".format(
                told.Get(), err_rho, err_u), end="")
    if verbose:
        print("")

    res.update(dict(err_rho=err_rho, err_u=err_u, err_T=sqrt(err_rho ** 2 + err_u ** 2),
                    err_l2l2=sqrt(l2l2_sum), err_bnd=sqrt(bnd_sum),
                    minnze=minnze, maxnze=maxnze, ndof=st_fes.ndof, res_max=res_max))
    return res


def grad_ex(cf, coords):
    """gradient of a scalar CoefficientFunction by symbolic differentiation"""
    return CF(tuple(cf.Diff(xi) for xi in coords))


def ConvergenceStudy(k=2, levels=(1, 2, 3, 4), **kwargs):
    """Simultaneous refinement in space and time (delta_t ~ h) with k_t = k_s = k."""
    from math import log
    print(f"===== convergence study, k = {k}, {kwargs} =====")
    prev = None
    keys = ("err_rho", "err_u", "err_l2l2", "err_bnd")
    print("{:>3} {:>8} ".format("lvl", "ndof") + " ".join("{:>12} {:>6}".format(hd, "eoc")
                                                          for hd in ("L2(T) rho", "L2(T) u", "L2(L2)", "L2(dQ)")))
    for lvl in levels:
        r = SolveWave(i_t=lvl, i_s=lvl, k_t=k, k_s=k, verbose=False, **kwargs)
        if prev is None:
            eocs = ("",) * len(keys)
        else:
            eocs = tuple("{:6.2f}".format(log(prev[key] / r[key]) / log(2)) for key in keys)
        print("{:>3} {:>8} ".format(lvl, r["ndof"]) + " ".join(
            "{:12.4e} {:>6}".format(r[key], e) for key, e in zip(keys, eocs)), flush=True)
        prev = r


if __name__ == "__main__":
    import sys
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    lmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    sol = sys.argv[3] if len(sys.argv) > 3 else 'cos'
    geom = sys.argv[4] if len(sys.argv) > 4 else 'moving_circle'
    geometry = sys.argv[5] if len(sys.argv) > 5 else 'isoparametric'
    datum = sys.argv[6] if len(sys.argv) > 6 else 'exact'
    ConvergenceStudy(k=k, levels=range(1, lmax + 1), sol=sol, geom=geom, geometry=geometry, datum=datum)
