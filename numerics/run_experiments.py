#!/usr/bin/env python3
"""
Driver reproducing the numerical experiments of the paper
"Unfitted space-time methods for the first-order wave system on moving domains".

Experiment groups
-----------------
  wave-conv   convergence studies of solve_wave.SolveWave (first-order wave system,
              Nitsche/upwind boundary term) on the translating disc, Delta t ~ h,
              k_t = k_s = k = 1, 2, 3. Configurations combine the discrete geometry
              (P1 level set without deformation / isoparametric) with the boundary
              datum on the discrete boundary (exact extended solution / physical
              datum rho_D = 0 / boundary value correction), see solve_wave.py.
  wave-3d     the same for the translating and pulsating sphere in 3D, k = 1, P1 geometry.
  demo        sound scattering at a moving submarine (st_wave_demo.WaveDemo) with the
              discrete potential flow as mean flow and an absorbing outer boundary;
              writes the figures of the paper.
  all         all of the above.

Usage
-----
  python3 run_experiments.py <group> [--list] [--only name1,name2] [--jobs N]
                             [--threads T] [--lmax L] [--outdir results]

  --list        print the configuration names of the group and exit
  --only        run only the named configurations (comma separated)
  --jobs N      run configurations in N parallel processes (each a subprocess of this
                script with --only <name>); default 1 = sequentially in this process
  --threads T   NGSolve threads per process (default 4)
  --lmax L      override the finest refinement level of the convergence studies

Outputs
-------
  <outdir>/<group>/<name>.log      stdout of the configuration
  <outdir>/<group>/<name>.csv      error table with estimated orders (convergence studies)
  frames/<tag>_fields.npz, fig_submarine_absorbing_poisson*.pdf   for the demonstration

Notes
-----
  * Memory: level 5 with k = 3 needs several GB per process; on a 14 GB machine do
    not run more than two such configurations in parallel.
"""
import argparse
import csv
import os
import subprocess
import sys
import time
from math import log

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)

# ---------------------------------------------------------------------------
# configurations
# ---------------------------------------------------------------------------
# wave convergence studies: name -> dict(k, lmax, kwargs for SolveWave); all on moving domains,
# translating disc (2D) with the cos profile unless stated otherwise.
#   geometry='p1'             : P1 level set geometry, no mesh deformation (setting of the analysis)
#   geometry='isoparametric'  : isoparametric space-time mesh deformation
#   datum='exact'/'physical'/'bvc'/'bvc2' : boundary datum on the surrogate boundary, see solve_wave.py
WAVE_CONV = {
    # (a) baseline of the analysis: k = 1, P1 geometry
    "k1_p1_exact":      dict(k=1, lmax=6, geometry="p1", datum="exact"),
    "k1_p1_physical":   dict(k=1, lmax=6, geometry="p1", datum="physical"),
    # (b) higher order on the P1 geometry: exact extended datum vs. physical datum vs. boundary value correction
    "k2_p1_exact":      dict(k=2, lmax=5, geometry="p1", datum="exact"),
    "k2_p1_physical":   dict(k=2, lmax=5, geometry="p1", datum="physical"),
    "k2_p1_bvc":        dict(k=2, lmax=5, geometry="p1", datum="bvc"),
    "k3_p1_exact":      dict(k=3, lmax=5, geometry="p1", datum="exact"),
    "k3_p1_physical":   dict(k=3, lmax=5, geometry="p1", datum="physical"),
    "k3_p1_bvc":        dict(k=3, lmax=5, geometry="p1", datum="bvc"),
    # (c) isoparametric geometry with the physical datum rho_D = 0
    "k1_iso_physical":  dict(k=1, lmax=6, geometry="isoparametric", datum="physical"),
    "k2_iso_physical":  dict(k=2, lmax=5, geometry="isoparametric", datum="physical"),
    "k3_iso_physical":  dict(k=3, lmax=5, geometry="isoparametric", datum="physical"),
}
# 3D: translating and pulsating sphere, k = 1, P1 geometry
WAVE3D_CONV = {
    "sphere_k1_p1_physical": dict(k=1, lmax=4, geom="moving_sphere", geometry="p1", datum="physical"),
    "sphere_k1_p1_exact":    dict(k=1, lmax=4, geom="moving_sphere", geometry="p1", datum="exact"),
}
WAVE_KEYS = ("err_rho", "err_u", "err_l2l2", "err_bnd")
WAVE_HEAD = ("L2(T) rho", "L2(T) u", "L2(L2) U", "L2(dQ) rho")


# demonstration of the paper: name -> kwargs for WaveDemo
DEMO = {
    "submarine_absorbing_poisson": dict(shape="submarine", outer_bc="absorbing", mean_flow="poisson", style="flow",
                                        nx=128, n_steps=240, k_s=2, k_t=1, tend=4.0, png_every=2),
}


# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------
class Tee:
    def __init__(self, path):
        self.f = open(path, "w")
        self.out = sys.stdout

    def write(self, s):
        self.out.write(s)
        self.f.write(s)

    def flush(self):
        self.out.flush()
        self.f.flush()


def run_study(solve, k, levels, keys, head, csv_path, **kwargs):
    """simultaneous refinement, prints the table and writes it as CSV"""
    print(f"===== k = {k}, levels {list(levels)}, {kwargs} =====")
    print("{:>3} {:>8} ".format("lvl", "ndof") + " ".join("{:>12} {:>5}".format(h, "eoc") for h in head))
    rows, prev = [], None
    t0 = time.time()
    for lvl in levels:
        r = solve(i_t=lvl, i_s=lvl, k_t=k, k_s=k, verbose=False, **kwargs)
        eoc = {key: (log(prev[key] / r[key]) / log(2) if prev and r[key] > 0 else float("nan")) for key in keys}
        print("{:>3} {:>8} ".format(lvl, r["ndof"]) + " ".join(
            "{:12.4e} {:5.2f}".format(r[key], eoc[key]) if prev else "{:12.4e} {:>5}".format(r[key], "")
            for key in keys), flush=True)
        rows.append(dict(lvl=lvl, ndof=r["ndof"], **{key: r[key] for key in keys},
                         **{"eoc_" + key: eoc[key] for key in keys}, time=time.time() - t0,
                         res_max=r.get("res_max", float("nan"))))
        if r.get("res_max", 0.) > 1e-8:
            print(f"    WARNING: max relative residual of the slab solves {r['res_max']:.2e}")
        prev = r
    with open(csv_path, "w", newline="") as f:
        wr = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        wr.writeheader()
        wr.writerows(rows)
    return rows


def run_wave(name, args, outdir):
    from solve_wave import SolveWave
    c = dict(WAVE_CONV.get(name) or WAVE3D_CONV[name])
    k, lmax = c.pop("k"), c.pop("lmax")
    lmax = args.lmax or lmax
    run_study(SolveWave, k, range(1, lmax + 1), WAVE_KEYS, WAVE_HEAD,
              os.path.join(outdir, name + ".csv"), n_threads=args.threads, solver="umfpack", **c)


def run_demo(name, args, outdir):
    from st_wave_demo import WaveDemo, render_paper_figure, render_energy_figure
    t0 = time.time()
    frames = WaveDemo(**DEMO[name], n_threads=args.threads, outdir="frames")
    print(f"{len(frames)} frames written in {time.time() - t0:.0f} s")
    npz = f"frames/{name}_fields.npz"
    print(render_paper_figure(npz))
    print(render_energy_figure(npz))


GROUPS = {
    "wave-conv": (lambda: WAVE_CONV, run_wave),
    "wave-3d":   (lambda: WAVE3D_CONV, run_wave),
    "demo":      (lambda: DEMO, run_demo),
}


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("group", choices=list(GROUPS) + ["all"])
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--only", default="")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--threads", type=int, default=4)
    ap.add_argument("--lmax", type=int, default=0)
    ap.add_argument("--outdir", default="results")
    args = ap.parse_args()

    groups = list(GROUPS) if args.group == "all" else [args.group]
    for group in groups:
        configs_fn, runner = GROUPS[group]
        configs = configs_fn()
        names = [n for n in args.only.split(",") if n] or list(configs)
        unknown = [n for n in names if n not in configs]
        if unknown:
            sys.exit(f"unknown configuration(s) {unknown}; available: {list(configs)}")
        if args.list:
            print(f"[{group}]")
            for n in names:
                print(f"  {n:24s} {configs[n]}")
            continue
        outdir = os.path.join(args.outdir, group)
        os.makedirs(outdir, exist_ok=True)

        if args.jobs > 1 and len(names) > 1:
            # fan out: one subprocess per configuration, at most --jobs at a time
            pending, running = list(names), []
            while pending or running:
                while pending and len(running) < args.jobs:
                    n = pending.pop(0)
                    log = open(os.path.join(outdir, n + ".log"), "w")
                    cmd = [sys.executable, "-u", __file__, group, "--only", n, "--threads", str(args.threads),
                           "--outdir", args.outdir] + (["--lmax", str(args.lmax)] if args.lmax else [])
                    running.append((n, subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT), log))
                    print(f"started {n}")
                time.sleep(5)
                still = []
                for n, p, log in running:
                    if p.poll() is None:
                        still.append((n, p, log))
                    else:
                        log.close()
                        print(f"finished {n} (exit {p.returncode})")
                running = still
        else:
            for n in names:
                tee = Tee(os.path.join(outdir, n + ".log")) if len(names) > 1 else None
                if tee:
                    sys.stdout = tee
                try:
                    print(f"##### {group}: {n}")
                    runner(n, args, outdir)
                finally:
                    if tee:
                        sys.stdout = tee.out
                        tee.f.close()


if __name__ == "__main__":
    main()
