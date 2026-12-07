"""
Demonstration: acoustic wave system (u, rho) on a 2D rectangle (water tank) with a
moving rigid obstacle (idealised submarine),

    D_t u + grad(rho) = 0,   D_t rho + div(u) = g     in Omega(t) = rectangle \\ hull(t),

  * source g: monopole in the top left corner, cosine in time with a Gaussian
    (radially decaying) amplitude, smoothly switched on,
  * hull boundary: wall condition  (u + w).n = V_hull.n  (rigid body velocity of the hull),
    imposed by the Nitsche/upwind-flux term on the unfitted boundary,
  * outer boundary of the rectangle: rho = 0 (pressure release), or a wall, or the
    first-order absorbing condition (incoming characteristic zero), all by the same
    flux construction on the fitted boundary.

Space-time machinery as in solve_wave.py (DG in time, H1 in space, isoparametric
space-time level set adaptation, upwind-in-time slab coupling, facet-patch ghost penalty).

mean_flow='none'      : Eulerian form (D_t = d_t), medium at rest, wall datum u.n = V_hull.n
                        (u contains the hydrodynamic flow around the hull).
mean_flow='potential' : split model D_t U + A U = F with D_t = d_t + w.grad, w = analytic potential
                        flow of the translating body in an unbounded fluid (Lamb), so that the hull
                        is a material surface of w; u is the acoustic perturbation only and the wall
                        datum is u.n = 0. Available for shape in {circle, ellipse}.
mean_flow='poisson'   : as 'potential', but w = grad(psi) with psi the potential flow in the tank,
                        computed per time slab by an unfitted space-time CutFEM solve of
                            -Lap psi = 0 in Omega(t),  d_n psi = V_hull.n on the hull,
                            d_n psi = 0 on the tank walls,  int_Omega(t) psi = 0,
                        so that all boundaries are material surfaces of w. Works for every shape.
                        The wall datum for the acoustic velocity is u.n = (V_hull - w).n, which
                        compensates the discretisation error of w on the hull.
                        Mean-flow gradient terms (u.grad)w of the linearised Euler equations are
                        omitted in both split models (they are O(M) relative to the kept terms).

shape='submarine'     : hull ellipse and sail ellipse united by a smooth minimum of the level sets
                        (small body, well resolved on the default meshes);
shape='submarine_planes': additionally a pair of thin stern planes (needs a fine mesh, see
                        SubmarineLevelSet).
vtk_every=n           : write all fields (rho, u, |u|, mean flow w, mesh deformation, level sets,
                        hull velocity, source) every n slabs to vtkout/demo_<tag>_*.vtu (+ .pvd
                        time series), for post-processing / movies independent of this script.

Usage:  python3 st_wave_demo.py [shape] [outer_bc] [nx] [n_steps] [k_s] [k_t] [mean_flow] [style]
        shape in {circle, ellipse, submarine}, outer_bc in {rho, un, absorbing},
        mean_flow in {none, potential, poisson}, style in {default, flow}
        e.g. python3 st_wave_demo.py submarine absorbing 96 200 2 1 poisson flow
        python3 st_wave_demo.py render frames/<tag>_fields.npz flow     # re-render saved fields
        python3 st_wave_demo.py paper frames/<tag>_fields.npz            # figure for the paper
"""
from ngsolve import *
from xfem import *
from math import pi
from ngsolve.meshes import *
from xfem.lset_spacetime import *
import numpy as np
import os

ngsglobals.msg_level = 0


def SoftMin(a, b, eps):
    """smooth minimum (C^inf), <= min(a,b), error <= eps*log(2)"""
    return -eps * log(exp(-a / eps) + exp(-b / eps))


def SubmarineLevelSet(xr, yr, a=0.35, b=0.15, eps=0.02, with_sail=True, with_planes=False, tp=0.06, p_box=3.):
    """
    Level set of the idealised submarine in body coordinates (xr, yr), bow at xr = -a,
    positive inside the body, negative in the fluid. Union (smooth minimum of the exterior
    distances, cf. SoftMin) of
      * hull:  ellipse with half axes (a, b)
      * sail:  ellipse with half axes (0.3 a, 0.8 b) centred at (-0.15 a, 0.8 b) (default shape)
      * stern planes (only with_planes=True): rounded box (exponent p_box, half thickness tp)
        through the hull near the stern; needs >= 3 elements across the planes to be resolved.
    Returns (levelset, list of parts).
    """
    def superellipse(cx, cy, hx, hy, p, scale):
        return scale * (1 - (((xr - cx) ** 2 / hx ** 2) ** (p / 2) + ((yr - cy) ** 2 / hy ** 2) ** (p / 2)) ** (1 / p))
    hull = superellipse(0., 0., a, b, 2., b)
    parts = [hull]
    if with_sail:
        parts.append(superellipse(-0.15 * a, 0.8 * b, 0.3 * a, 0.8 * b, 2., 0.8 * b))
    if with_planes:
        parts.append(superellipse(0.82 * a, 0., tp, b + 0.09, p_box, tp))
    lset = hull
    for p in parts[1:]:
        lset = -SoftMin(-lset, -p, eps)
    return lset, parts


def WaveDemo(shape='ellipse', outer_bc='rho', nx=96, n_steps=200, k_s=2, k_t=1, k_lset=None,
             tend=4.0, gamma=0.05, gamma_N=1.0, mean_flow='none', gamma_pot=0.1,
             # domain
             xmin=-2., xmax=2., ymin=-1., ymax=1.,
             # hull motion: centre c(t) = (cx0 + vx*s(t), cy0 + ay*sin(2 pi t / Ty)),
             # s(t) = t - tau (1 - exp(-t/tau)): velocity vx (1 - exp(-t/tau)), smooth start
             cx0=0.6, cy0=0.0, vx=-0.25, tau_hull=0.3, ay=0.0, Ty=2.0,
             # hull size (ellipse / circle radius b / submarine: half length a, half height b)
             a=0.35, b=0.15,
             # source: g = A cos(omega t) exp(-|x-xs|^2/sigma^2) ramp(t)
             xs=(-1.6, 0.7), sigma=0.12, omega=2 * pi * 2.0, A=20., t_ramp=0.25,
             # output
             png_every=2, vtk_every=0, outdir='frames', tag=None, style='default', save_fields=True,
             n_threads=8, solver="umfpack", verbose=True):
    SetNumThreads(n_threads)
    if k_lset is None:
        k_lset = max(k_t, k_s)
    a_hull, b_hull = a, b            # (the name `a` is reused for the bilinear form below)
    tag = tag or f"{shape}_{outer_bc}" + ({"none": "", "potential": "_potflow", "poisson": "_poisson"}[mean_flow])
    os.makedirs(outdir, exist_ok=True)

    time_order = 2 * max(k_t, k_lset) + 2
    delta_t = tend / n_steps
    told = Parameter(0.)
    t = told + delta_t * tref

    # ------------------------------------------------------------------
    # moving hull: rigid translation (+ optional vertical oscillation)
    # ------------------------------------------------------------------
    cx = cx0 + vx * (t - tau_hull * (1 - exp(-t / tau_hull)))
    cy = cy0 + ay * sin(2 * pi * t / Ty)
    V_hull = CF((cx.Diff(t), cy.Diff(t)))          # hull velocity (rigid translation)
    xr, yr = x - cx, y - cy
    if shape == 'circle':
        R = b
        lset_hole = R - sqrt(xr ** 2 + yr ** 2)                      # > 0 inside the hole, < 0 in the fluid
    elif shape == 'ellipse':
        lset_hole = b * (1 - sqrt((xr / a) ** 2 + (yr / b) ** 2))
    elif shape == 'submarine':
        lset_hole, _ = SubmarineLevelSet(xr, yr, a=a, b=b)
    elif shape == 'submarine_planes':
        lset_hole, _ = SubmarineLevelSet(xr, yr, a=a, b=b, with_planes=True)
    else:
        raise Exception("unknown shape " + shape)
    levelset = lset_hole         # lset_hole < 0 in the fluid: NEG = rectangle minus hole

    # ------------------------------------------------------------------
    # mesh and spaces
    # ------------------------------------------------------------------
    ny = int(round(nx * (ymax - ymin) / (xmax - xmin)))
    mesh = MakeStructured2DMesh(quads=False, nx=nx, ny=ny,
                                mapping=lambda x, y: ((xmax - xmin) * x + xmin, (ymax - ymin) * y + ymin))
    V = VectorH1(mesh, order=k_s, dgjumps=True)
    Q = H1(mesh, order=k_s, dgjumps=True)
    tfe = ScalarTimeFE(k_t)
    st_fes = (tfe * V) * (tfe * Q)
    if verbose:
        print(f"shape={shape}, outer_bc={outer_bc}, nx={nx}, ny={ny}, n_steps={n_steps}, "
              f"dt={delta_t:.4f}, k_s={k_s}, k_t={k_t}, mean_flow={mean_flow}, ndof={st_fes.ndof}")

    lsetadap = LevelSetMeshAdaptation_Spacetime(mesh, order_space=k_lset, order_time=k_lset,
                                                threshold=0.5)
    gfu = GridFunction(st_fes)
    gf_u, gf_rho = gfu.components
    u_last = CreateTimeRestrictedGF(gf_u, 1)
    rho_last = CreateTimeRestrictedGF(gf_rho, 1)
    u_last_l2 = GridFunction(VectorL2(mesh, order=k_s))
    rho_last_l2 = GridFunction(L2(mesh, order=k_s))

    (u, rho), (v, q) = st_fes.TnT()
    h = specialcf.mesh_size
    n_out = specialcf.normal(2)

    ba_facets = BitArray(mesh.nfacet)
    ci = CutInfo(mesh, time_order=0)
    lset_p1 = lsetadap.levelsetp1
    dQ = delta_t * dCut(lset_p1[INTERVAL], NEG, time_order=time_order,
                        deformation=lsetadap.deformation[INTERVAL],
                        definedonelements=ci.GetElementsOfType(HASNEG))
    dQ_hull = delta_t * dCut(lset_p1[INTERVAL], IF, time_order=time_order,
                             deformation=lsetadap.deformation[INTERVAL],
                             definedonelements=ci.GetElementsOfType(IF))
    dOmold = dCut(lset_p1[BOTTOM], NEG, deformation=lsetadap.deformation[BOTTOM],
                  definedonelements=ci.GetElementsOfType(HASNEG), tref=0)
    dw = delta_t * dFacetPatch(definedonelements=ba_facets, time_order=time_order,
                               deformation=lsetadap.deformation[INTERVAL])
    dst = delta_t * dxtref(mesh, time_order=time_order, skeleton=True, vb=BND)   # outer boundary

    n_h = grad(lset_p1[INTERVAL]) / Norm(grad(lset_p1[INTERVAL]))   # outer normal of the fluid domain

    def dt(zz):
        return 1.0 / delta_t * dtref(zz)

    # ------------------------------------------------------------------
    # mean flow w
    # ------------------------------------------------------------------
    a_pot = f_pot = gf_pot = None
    if mean_flow == 'none':
        w_conv = CF((0., 0.))
        u_wall = V_hull                 # u contains the hydrodynamic flow: u.n = V_hull.n
    elif mean_flow == 'potential':
        # analytic potential flow of the translating body (fluid at rest at infinity)
        U1, U2 = V_hull[0], V_hull[1]
        if shape == 'circle':
            R = b
            r2 = xr ** 2 + yr ** 2 + 1e-14
            phi = -R ** 2 * (U1 * xr + U2 * yr) / r2                       # 2D dipole
        elif shape == 'ellipse':
            # elliptic coordinates x' = c cosh(xi) cos(eta), y' = c sinh(xi) sin(eta), c^2 = a^2 - b^2,
            # body surface xi = xi0 with e^{xi0} = (a+b)/c; Lamb (1932), Sec. 71:
            #   phi = -e^{xi0 - xi} (U1 b cos(eta) + U2 a sin(eta))
            c2 = a ** 2 - b ** 2
            Bq = xr ** 2 + yr ** 2 - c2
            sh2 = (Bq + sqrt(Bq ** 2 + 4 * c2 * yr ** 2)) / (2 * c2)     # sinh^2(xi)
            sh = sqrt(sh2 + 1e-14)
            ch = sqrt(1 + sh2)
            e_mxi = ch - sh                                            # e^{-xi}
            e_xi0 = (a + b) / sqrt(c2)
            cos_eta = xr / (sqrt(c2) * ch)
            sin_eta = yr / (sqrt(c2) * sh)
            phi = -e_xi0 * e_mxi * (U1 * b * cos_eta + U2 * a * sin_eta)
        else:
            raise Exception("analytic potential flow only for circle/ellipse; use mean_flow='poisson'")
        w_conv = CF((phi.Diff(x), phi.Diff(y)))
        u_wall = CF((0., 0.))           # perturbation does not penetrate the co-moving wall
    elif mean_flow == 'poisson':
        # unfitted space-time CutFEM for the potential psi on each slab:
        #   (grad psi, grad chi)_Q + ghost penalty + mean value constraint = (V_hull.n, chi)_{hull}
        # (the null space, spatial constants x P^{k_t}(I_n), is fixed by k_t + 1 Lagrange
        # multipliers testing against the monomials tref^j; a space-time NumberSpace is not available)
        P = H1(mesh, order=k_s, dgjumps=True)
        st_pot = FESpace([tfe * P] + [NumberSpace(mesh) for _ in range(k_t + 1)])
        trial, test = st_pot.TnT()
        psi, chi = trial[0], test[0]
        a_pot = RestrictedBilinearForm(st_pot, "a_pot", check_unused=False,
                                       element_restriction=ci.GetElementsOfType(HASNEG),
                                       facet_restriction=ba_facets)
        a_pot += InnerProduct(grad(psi), grad(chi)) * dQ
        for j in range(k_t + 1):
            a_pot += (psi * test[1 + j] + trial[1 + j] * chi) * tref ** j * dQ
        a_pot += h ** (-2) * gamma_pot * (psi - psi.Other()) * (chi - chi.Other()) * dw
        f_pot = LinearForm(st_pot)
        f_pot += InnerProduct(V_hull, n_h) * chi * dQ_hull
        gf_pot = GridFunction(st_pot)
        w_conv = grad(gf_pot.components[0])
        u_wall = V_hull - w_conv        # (u + w).n = V_hull.n on the hull
    else:
        raise Exception("unknown mean_flow " + mean_flow)

    # ------------------------------------------------------------------
    # source (monopole in the rho equation)
    # ------------------------------------------------------------------
    ramp = IfPos(t - t_ramp, 1., sin(0.5 * pi * t / t_ramp) ** 2)
    g_src = (A * cos(omega * t) * exp(-((x - xs[0]) ** 2 + (y - xs[1]) ** 2) / sigma ** 2) * ramp).Compile()

    # material derivative w.r.t. the mean flow w_conv (zero in the Eulerian form),
    # including the mesh-velocity correction of the space-time deformation
    def Dt_s(zz):
        return dt(zz) - InnerProduct(dt(lsetadap.deform), grad(zz)) + InnerProduct(w_conv, grad(zz))

    def Dt_v(zz):
        return dt(zz) - grad(zz) * dt(lsetadap.deform) + grad(zz) * w_conv

    def div_(zz):
        return grad(zz)[0, 0] + grad(zz)[1, 1]

    a = RestrictedBilinearForm(st_fes, "a", check_unused=False,
                               element_restriction=ci.GetElementsOfType(HASNEG),
                               facet_restriction=ba_facets)
    f = LinearForm(st_fes)

    a += (InnerProduct(Dt_v(u), v) + Dt_s(rho) * q) * dQ
    a += (InnerProduct(grad(rho), v) + div_(u) * q) * dQ
    # hull: wall condition u.n = u_wall.n  (flux form, cf. solve_wave bc='un')
    a += (gamma_N * InnerProduct(u, n_h) * InnerProduct(v, n_h) - InnerProduct(u, n_h) * q) * dQ_hull
    f += (gamma_N * InnerProduct(u_wall, n_h) * InnerProduct(v, n_h) - InnerProduct(u_wall, n_h) * q) * dQ_hull
    # outer boundary (fitted)
    if outer_bc == 'rho':          # pressure release rho = 0
        a += (-rho * InnerProduct(v, n_out) + gamma_N * rho * q) * dst
    elif outer_bc == 'un':         # rigid wall u.n = 0
        a += (gamma_N * InnerProduct(u, n_out) * InnerProduct(v, n_out) - InnerProduct(u, n_out) * q) * dst
    elif outer_bc == 'absorbing':  # incoming characteristic u.n - rho = 0 (impedance Z = 1)
        a += 0.5 * (InnerProduct(u, n_out) - rho) * (InnerProduct(v, n_out) - q) * dst
    else:
        raise Exception("unknown outer_bc " + outer_bc)
    # upwind in time
    a += (InnerProduct(u, v) + rho * q) * dOmold
    f += (InnerProduct(u_last_l2, v) + rho_last_l2 * q) * dOmold
    # ghost penalty
    a += h ** (-1) * gamma * (InnerProduct(u - u.Other(), v - v.Other())
                              + (rho - rho.Other()) * (q - q.Other())) * dw
    # source
    f += g_src * q * dQ

    # zero initial data
    u_last_l2.vec[:] = 0.
    rho_last_l2.vec[:] = 0.
    lsetadap.ProjectOnUpdate([u_last_l2, rho_last_l2])
    # NOTE: the deformation is computed once per slab, inside the time loop (as in the ngsxfem
    # demos). A second CalcDeformation call at t = 0 would re-project the initial data with the
    # wrong pair of deformations (top of the first slab instead of the identity).

    if vtk_every:
        # fields at the end of each slab, on the undeformed background mesh; "deform" is the
        # isoparametric mesh deformation (apply "warp by vector" in ParaView for the curved
        # geometry), "lset" the P1 level set, "lset_exact" the exact one (fluid: < 0), "w" the
        # mean flow, "V_hull" the rigid body velocity, "source" the monopole source g.
        os.makedirs("vtkout", exist_ok=True)
        w_top = fix_tref(w_conv, 1)
        pad = lambda v: CF((v[0], v[1], 0.))     # 3-component vectors: ParaView warps/glyphs them directly
        vtk = VTKOutput(mesh, coefs=[rho_last, pad(u_last), Norm(u_last), pad(w_top), pad(lsetadap.deformation[TOP]),
                                     lset_p1[TOP], fix_tref(levelset, 1), pad(fix_tref(V_hull, 1)), fix_tref(g_src, 1)],
                        names=["rho", "u", "umag", "w", "deform", "lset", "lset_exact", "V_hull", "source"],
                        filename="vtkout/demo_" + tag, subdivision=2, order=1)

    # ------------------------------------------------------------------
    # sampling on a fine grid for the plots (hole masked with the exact level set)
    # ------------------------------------------------------------------
    npx = 6 * nx
    npy = int(round(npx * (ymax - ymin) / (xmax - xmin)))
    X, Y = np.meshgrid(np.linspace(xmin, xmax, npx), np.linspace(ymin, ymax, npy))
    mpts = mesh(X.ravel(), Y.ravel())
    lset_top = fix_tref(levelset, 1)   # exact level set at the end of the slab (told updated below)
    w_top = fix_tref(w_conv, 1)        # mean flow at the end of the slab (same CF as in the VTK output)
    data = dict(steps=[], times=[], rho=[], umag=[], mask=[], wx=[], wy=[], energy=[])

    def sample(step, tcur):
        mask = lset_top(mpts).reshape(X.shape) > 0        # inside the hole
        Ux = u_last[0](mpts).reshape(X.shape)
        Uy = u_last[1](mpts).reshape(X.shape)
        data["steps"].append(step)
        data["times"].append(tcur)
        data["rho"].append(rho_last(mpts).reshape(X.shape).astype(np.float32))
        data["umag"].append(np.sqrt(Ux ** 2 + Uy ** 2).astype(np.float32))
        data["mask"].append(mask)
        if mean_flow != 'none':
            Wx = w_top[0](mpts).reshape(X.shape); Wy = w_top[1](mpts).reshape(X.shape)
            Wx[mask] = 0.; Wy[mask] = 0.        # the flow is meaningless inside the hull
            data["wx"].append(Wx.astype(np.float32))
            data["wy"].append(Wy.astype(np.float32))

    import time as _time
    t0 = _time.time()
    for step in range(1, n_steps + 1):
        lsetadap.CalcDeformation(levelset)
        tmp = ngsxfemglobals.do_naive_timeint
        ngsxfemglobals.do_naive_timeint = False
        ci.Update(lset_p1[INTERVAL], time_order=0)
        ngsxfemglobals.do_naive_timeint = tmp
        ba_facets[:] = GetFacetsWithNeighborTypes(mesh, a=ci.GetElementsOfType(HASNEG),
                                                  b=ci.GetElementsOfType(HASNEG))

        with TaskManager():
            if a_pot is not None:
                # mean flow of this slab
                active_pot = GetDofsOfElements(st_pot, ci.GetElementsOfType(HASNEG))
                a_pot.Assemble(reallocate=True)
                f_pot.Assemble()
                inv_pot = a_pot.mat.Inverse(active_pot, inverse=solver)
                gf_pot.vec.data = inv_pot * f_pot.vec
                del inv_pot
            active_dofs = GetDofsOfElements(st_fes, ci.GetElementsOfType(HASNEG))
            a.Assemble(reallocate=True)
            f.Assemble()
            inv = a.mat.Inverse(active_dofs, inverse=solver)
            gfu.vec.data = inv * f.vec
            del inv

        RestrictGFInTime(spacetime_gf=gf_u, reference_time=1.0, space_gf=u_last)
        RestrictGFInTime(spacetime_gf=gf_rho, reference_time=1.0, space_gf=rho_last)
        u_last_l2.Set(u_last)
        rho_last_l2.Set(rho_last)

        tcur = told.Get() + delta_t
        if vtk_every and step % vtk_every == 0:
            vtk.Do(time=tcur)
        if png_every and step % png_every == 0:
            sample(step, tcur)
        # energy in the fluid domain (diagnostic)
        E = 0.5 * Integrate((InnerProduct(u_last, u_last) + rho_last ** 2)
                            * dCut(lset_p1[TOP], NEG, deformation=lsetadap.deformation[TOP],
                                   definedonelements=ci.GetElementsOfType(HASNEG), tref=1, order=2 * k_s), mesh)
        data["energy"].append((tcur, E))
        told.Set(tcur)
        if verbose:
            print(f"\rstep {step:4d}/{n_steps}, t = {tcur:7.4f}, energy = {E:10.4e}, "
                  f"{_time.time() - t0:6.0f} s", end="", flush=True)
    if verbose:
        print("")
    if not data["steps"]:
        return []
    fields = dict(X=X, Y=Y, steps=np.array(data["steps"]), times=np.array(data["times"]),
                  rho=np.array(data["rho"]), umag=np.array(data["umag"]), mask=np.array(data["mask"]),
                  xs=np.array(xs), tag=tag, mean_flow=mean_flow, energy=np.array(data["energy"]),
                  params=np.array(repr(dict(shape=shape, outer_bc=outer_bc, nx=nx, ny=ny, n_steps=n_steps, k_s=k_s,
                                            k_t=k_t, tend=tend, a=a_hull, b=b_hull, vx=vx, ay=ay, omega=omega, sigma=sigma,
                                            A=A, ndof=st_fes.ndof))))
    if mean_flow != 'none':
        fields["wx"] = np.array(data["wx"])
        fields["wy"] = np.array(data["wy"])
    if save_fields:
        np.savez_compressed(f"{outdir}/{tag}_fields.npz", **fields)
    return render_frames(fields, style=style, outdir=outdir)


def load_fields(fields):
    if isinstance(fields, str):
        zz = np.load(fields, allow_pickle=True)
        fields = {k: zz[k] for k in zz.files}
        fields["tag"] = str(fields["tag"]); fields["mean_flow"] = str(fields["mean_flow"])
    return fields


def render_frames(fields, style='default', outdir='frames', every=1, dpi=110):
    """
    Render PNG frames from the sampled fields (dict or path of an .npz written by WaveDemo).
    style='default': rho and |u|;  style='flow': additionally the mean flow |w| with arrows.
    """
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fields = load_fields(fields)
    X, Y, xs, tag = fields["X"], fields["Y"], fields["xs"], fields["tag"]
    masks = fields["mask"]
    rho = np.ma.array(fields["rho"], mask=masks)
    umag = np.ma.array(fields["umag"], mask=masks)
    vr = max(float(np.percentile(np.abs(rho.compressed()), 99)), 1e-12)
    vu = max(float(np.percentile(umag.compressed(), 99)), 1e-12)
    has_flow = "wx" in fields and style == 'flow'
    if has_flow:
        wx = np.ma.array(fields["wx"], mask=masks)
        wy = np.ma.array(fields["wy"], mask=masks)
        wmag = np.sqrt(wx ** 2 + wy ** 2)
        vw = max(float(np.max(wmag)), 1e-12)
        sub = max(1, X.shape[1] // 48)             # arrow subsampling
    names = []
    for i in range(0, len(fields["steps"]), every):
        step, tcur = int(fields["steps"][i]), float(fields["times"][i])
        nrow = 3 if has_flow else 2
        fig, axs = plt.subplots(nrow, 1, figsize=(8, 4.2 * nrow), constrained_layout=True)
        im0 = axs[0].pcolormesh(X, Y, rho[i], cmap="RdBu_r", vmin=-vr, vmax=vr, shading="auto")
        axs[0].set_title(f"density / pressure perturbation, t = {tcur:.3f}")
        fig.colorbar(im0, ax=axs[0], shrink=0.8)
        im1 = axs[1].pcolormesh(X, Y, umag[i], cmap="magma", vmin=0, vmax=vu, shading="auto")
        axs[1].set_title("acoustic velocity magnitude" if has_flow else "velocity magnitude")
        fig.colorbar(im1, ax=axs[1], shrink=0.8)
        if has_flow:
            im2 = axs[2].pcolormesh(X, Y, wmag[i], cmap="viridis", vmin=0, vmax=vw, shading="auto")
            fig.colorbar(im2, ax=axs[2], shrink=0.8)
            Xs, Ys = X[::sub, ::sub], Y[::sub, ::sub]
            Wx, Wy = wx[i][::sub, ::sub], wy[i][::sub, ::sub]
            weak = np.sqrt(Wx ** 2 + Wy ** 2) < 0.015 * vw          # suppress arrows in the far field
            Wx, Wy = np.ma.array(Wx, mask=weak), np.ma.array(Wy, mask=weak)
            axs[2].quiver(Xs, Ys, Wx, Wy, color="white", scale=5 * vw, scale_units="width",
                          width=0.0025, headwidth=3.5, minlength=0.3, pivot="mid")
            axs[2].set_title(f"mean flow w, max |w| = {float(np.max(wmag[i])):.3f}")
        for ax in axs:
            ax.set_aspect("equal")
            ax.set_facecolor("0.35")
            ax.plot(*xs, "w+", ms=8)
        fname = f"{outdir}/{tag}_{style}_{step:05d}.png" if style != 'default' else f"{outdir}/{tag}_{step:05d}.png"
        fig.savefig(fname, dpi=dpi)
        plt.close(fig)
        names.append(fname)
    return names


def render_paper_figure(fields, times=(1.0, 2.0, 3.0, 4.0), fname=None, flow_time=None, dpi=200):
    """
    Figure for the paper: snapshots of rho at the given times (2 x 2 grid) and, if a mean
    flow is present, one panel with |w| and streamline arrows at `flow_time`.
    Writes <fname>.pdf and <fname>.png.
    """
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fields = load_fields(fields)
    X, Y, xs, tag = fields["X"], fields["Y"], fields["xs"], fields["tag"]
    masks = fields["mask"]
    rho = np.ma.array(fields["rho"], mask=masks)
    vr = max(float(np.percentile(np.abs(rho.compressed()), 99.5)), 1e-12)
    fname = fname or f"fig_{tag}"
    idx = [int(np.argmin(np.abs(fields["times"] - tt))) for tt in times]
    ncol = 2
    nrow = (len(times) + 1) // 2
    fig, axs = plt.subplots(nrow, ncol, figsize=(9.6, 2.5 * nrow), constrained_layout=True)
    axs = np.atleast_1d(axs).ravel()
    for ax, i in zip(axs, idx):
        im = ax.pcolormesh(X, Y, rho[i], cmap="RdBu_r", vmin=-vr, vmax=vr, shading="auto", rasterized=True)
        ax.contour(X, Y, masks[i].astype(float), levels=[0.5], colors="k", linewidths=0.6)
        ax.set_title(f"$t = {float(fields['times'][i]):.2f}$", fontsize=10)
        ax.set_aspect("equal")
        ax.set_facecolor("0.6")
        ax.set_xticks([]); ax.set_yticks([])
        ax.plot(*xs, "k+", ms=6, mew=0.8)
    for ax in axs[len(idx):]:
        ax.axis("off")
    fig.colorbar(im, ax=axs.tolist(), shrink=0.8, label=r"$\rho_h$", pad=0.01)
    fig.savefig(fname + ".pdf", dpi=dpi, bbox_inches="tight")
    fig.savefig(fname + ".png", dpi=dpi, bbox_inches="tight")
    plt.close(fig)
    out = [fname + ".pdf"]
    if "wx" in fields:
        i = int(np.argmin(np.abs(fields["times"] - (flow_time if flow_time is not None else times[-1]))))
        wx = np.ma.array(fields["wx"][i], mask=masks[i])
        wy = np.ma.array(fields["wy"][i], mask=masks[i])
        wmag = np.sqrt(wx ** 2 + wy ** 2)
        # zoom on the hull
        cols = np.where(masks[i].any(axis=0))[0]
        rows = np.where(masks[i].any(axis=1))[0]
        x0, x1 = X[0, cols[0]], X[0, cols[-1]]
        y0, y1 = Y[rows[0], 0], Y[rows[-1], 0]
        mx, my = 0.5 * (x1 - x0), 0.9 * (y1 - y0)
        fig, ax = plt.subplots(1, 1, figsize=(6.4, 3.0), constrained_layout=True)
        im = ax.pcolormesh(X, Y, wmag, cmap="viridis", vmin=0, shading="auto", rasterized=True)
        ax.contour(X, Y, masks[i].astype(float), levels=[0.5], colors="w", linewidths=0.8)
        sub = max(1, X.shape[1] // 120)
        sl = (slice(None, None, sub), slice(None, None, sub))
        ax.streamplot(X[0, ::sub], Y[::sub, 0], np.ma.filled(wx[sl], 0.), np.ma.filled(wy[sl], 0.),
                      color="w", linewidth=0.5, density=1.4, arrowsize=0.7)
        ax.set_xlim(x0 - mx, x1 + mx); ax.set_ylim(max(y0 - my, Y.min()), min(y1 + my, Y.max()))
        ax.set_aspect("equal")
        ax.set_facecolor("0.6")
        ax.set_title(f"mean flow $|\\mathbf{{w}}_h|$, $t = {float(fields['times'][i]):.2f}$", fontsize=10)
        ax.set_xticks([]); ax.set_yticks([])
        fig.colorbar(im, ax=ax, shrink=0.9, pad=0.01)
        fig.savefig(fname + "_flow.pdf", dpi=dpi, bbox_inches="tight")
        fig.savefig(fname + "_flow.png", dpi=dpi, bbox_inches="tight")
        plt.close(fig)
        out.append(fname + "_flow.pdf")
    return out


def render_energy_figure(fields, times=(1.0, 2.0, 3.0, 4.0), fname=None, height=2.0, width=2.6):
    """
    Acoustic energy E(t) = 1/2 ||U_h(t)||^2_{Omega_h(t)} over time (recorded after every slab),
    snapshot times of the paper figure marked by thin vertical lines. Writes <fname>_energy.pdf/.png.
    The default height matches the mean-flow panel of render_paper_figure.
    """
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    fields = load_fields(fields)
    fname = fname or f"fig_{fields['tag']}"
    tE = np.concatenate([[0.], fields["energy"][:, 0]])   # U_h(0) = 0
    E = np.concatenate([[0.], fields["energy"][:, 1]])
    fig, ax = plt.subplots(1, 1, figsize=(width, height), constrained_layout=True)
    for tt in times:
        ax.axvline(tt, color="0.8", lw=0.6, zorder=0)
    ax.plot(tE, E, color="k", lw=1.2)
    ax.set_xlim(0, tE[-1]); ax.set_ylim(0, 1.05 * E.max())
    ax.set_xlabel("$t$")
    ax.set_title(r"acoustic energy $\frac{1}{2}\|\mathbf{U}_h(t)\|^2_{\Omega^h(t)}$", fontsize=9)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    ax.tick_params(labelsize=7)
    fig.savefig(fname + "_energy.pdf", bbox_inches="tight")
    fig.savefig(fname + "_energy.png", dpi=200, bbox_inches="tight")
    plt.close(fig)
    return [fname + "_energy.pdf"]


if __name__ == "__main__":
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == 'render':
        # python3 st_wave_demo.py render <fields.npz> [style] [every]
        npz = sys.argv[2]
        style = sys.argv[3] if len(sys.argv) > 3 else 'flow'
        every = int(sys.argv[4]) if len(sys.argv) > 4 else 1
        names = render_frames(npz, style=style, every=every)
        print(f"{len(names)} frames rendered, first: {names[0] if names else None}")
        sys.exit(0)
    if len(sys.argv) > 1 and sys.argv[1] == 'paper':
        npz = sys.argv[2]
        times = tuple(float(s) for s in sys.argv[3].split(",")) if len(sys.argv) > 3 else (1.0, 2.0, 3.0, 4.0)
        print(render_paper_figure(npz, times=times))
        print(render_energy_figure(npz, times=times))
        sys.exit(0)
    if len(sys.argv) > 1 and sys.argv[1] == 'energy':
        print(render_energy_figure(sys.argv[2]))
        sys.exit(0)
    shape = sys.argv[1] if len(sys.argv) > 1 else 'ellipse'
    outer_bc = sys.argv[2] if len(sys.argv) > 2 else 'rho'
    nx = int(sys.argv[3]) if len(sys.argv) > 3 else 96
    n_steps = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    k_s = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    k_t = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    mean_flow = sys.argv[7] if len(sys.argv) > 7 else 'none'
    style = sys.argv[8] if len(sys.argv) > 8 else ('flow' if mean_flow != 'none' else 'default')
    kw = {}
    frames = WaveDemo(shape=shape, outer_bc=outer_bc, nx=nx, n_steps=n_steps, k_s=k_s, k_t=k_t,
                      mean_flow=mean_flow, style=style, **kw)
    print(f"{len(frames)} frames written; movie: ffmpeg -framerate 15 -pattern_type glob -i 'frames/{shape}_{outer_bc}_*.png' -pix_fmt yuv420p demo_{shape}_{outer_bc}.mp4")
