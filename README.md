# st_wave_release

Supplementary material for the paper

> E. Burman, S. Frei, F. Heimann, J. Reichle,
> *Unfitted space-time methods for the first-order wave system on moving domains*.

The repository has two independent parts:

- `lean/` – a Lean 4 formalisation of the stability and error analysis (Sections 4 and 5 of the paper),
- `numerics/` – the scripts that reproduce the numerical experiments (Section 6).

## Lean formalisation (`lean/`)

### What is verified

The formalisation works in an abstract setting: function spaces are real vector spaces and all
integrals are abstract symmetric positive semidefinite bilinear forms. The analytical ingredients
of the paper are **assumptions**, collected in `StWave/Setting.lean`. Lean verifies that the
results of Sections 4 and 5 follow from them, with explicit constants.

Assumed (not proven in Lean):

- integration by parts on the discrete space-time domain and the bound on the geometric mismatch
  term (of Lemma "Geometric mismatch" only the identity `B_h = B_mc + mismatch` is derived),
- the trace inequalities, the inverse inequalities in space and time and the ghost penalty estimates,
- the Oswald interpolation estimate, the stability and commutator estimates of the `L^2` projection
  in time, and the product rule behind the ghost penalty estimate of coefficient products,
- the interpolation estimates,
- the properties of the exponential weight `e^{-αt}`.

Not formalised: the energy identity of the continuous problem (only its Gronwall step is, in
`Energy.lean`), and the estimate showing that the projected physical boundary datum satisfies the
datum assumption with `m = 2`.

`Model.lean` shows that the assumptions are not contradictory, by means of a trivial model
(all forms zero). The case of an exactly resolved geometry is the instance with vanishing mismatch
form and `C_D = 0`.

The estimates are stated in squared (Young) form with explicit constants. The dependence of
the continuity constant on the parameters is not the sharp one stated in the paper.

### Files

| File | Content | Paper |
|---|---|---|
| `Basic.lean` | semi-inner products, elementary inequalities | |
| `Setting.lean` | the abstract setting and **all assumptions**; norms and forms | Sections 3, 4 |
| `Lemmas.lean` | discrete trace inequality, coefficient products, discrete residual | `lem:trace`, `lem:coef`, `lem:LLh` |
| `Forms.lean` | algebra of the bilinear forms, mismatch identity `B_h = B_mc + mismatch` | `lem:mismatch` |
| `SymTest.lean` | testing with `e^{-αt} U` | `lem:symtest` |
| `SymTest2.lean` | testing with the projected weighted function | `lem:symtest2` |
| `ResTest.lean` | testing with the discrete residual `h L_h U` | `lem:restest` |
| `Stability.lean` | bounds of the test functions, inf-sup stability, unique solvability | `lem:testbound`, `thm:infsup` |
| `Error.lean` | continuity, consistency, datum functional, Strang-type estimate | `lem:cont`, `lem:consist`, `prop:strang` |
| `Apriori.lean` | a priori error bounds | `thm:apriori`, `cor:apriori` |
| `Model.lean` | consistency of the assumptions | |
| `Energy.lean` | Gronwall step of the energy estimate | `lem:energy` |

The labels in the last column are the LaTeX labels of the paper; the doc comments in the Lean
files refer to them.

### Checking

Install Lean via [elan](https://github.com/leanprover/elan). Then

```
cd lean
lake exe cache get    # precompiled Mathlib
lake build
```

The toolchain (`leanprover/lean4:v4.37.0-rc1`) and the Mathlib revision are pinned in
`lean-toolchain` and `lake-manifest.json`. The build completes without `sorry`; the main theorems
depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms StWave.ExpWeight.apriori'`).

## Numerical experiments (`numerics/`)

### Requirements

Python 3 with [NGSolve](https://ngsolve.org) and [ngsxfem](https://github.com/ngsxfem/ngsxfem)
(with space-time support), `numpy` and `matplotlib`. The results of the paper were computed with
NGSolve 6.2.2606 and ngsxfem 2.2.2609.dev0 (submarine example: ngsxfem 2.1.2607.dev0), using the
sparse direct solver `umfpack`.

### Files

| File | Content |
|---|---|
| `solve_wave.py` | the method for the manufactured solutions (translating disc, translating and pulsating sphere) |
| `st_wave_demo.py` | sound scattering at a moving submarine, including the discrete potential flow |
| `run_experiments.py` | driver with all configurations of the paper |
| `make_tables.py` | generates the LaTeX tables from the results |

### Reproduction

```
cd numerics
python3 run_experiments.py all --list          # show all configurations
python3 run_experiments.py wave-conv           # Tables 6.1-6.3 (2D, translating disc)
python3 run_experiments.py wave-3d             # Table 6.4 (3D)
python3 make_tables.py                         # writes tables/tab_*.tex
python3 run_experiments.py demo --threads 8    # submarine figure
```

| Paper | Configurations | Output |
|---|---|---|
| Table 6.1 (`k = 1`, P1 geometry) | `k1_p1_exact`, `k1_p1_physical` | `tables/tab_k1_p1.tex` |
| Table 6.2 (`k = 2, 3`, P1 geometry, data (E), (P), (B)) | `k{2,3}_p1_{exact,physical,bvc}` | `tables/tab_p1_ho.tex` |
| Table 6.3 (isoparametric geometry) | `k{1,2,3}_iso_physical` | `tables/tab_iso.tex` |
| Table 6.4 (3D) | `sphere_k1_p1_{exact,physical}` | `tables/tab_3d.tex` |
| Figure 6.1 (submarine) | `submarine_absorbing_poisson` | `fig_submarine_absorbing_poisson{,_flow,_energy}.pdf` |

Single configurations are run with `--only name1,name2`, several in parallel processes with
`--jobs N`. The tables show refinement levels 2 and higher (`make_tables.py --lmin`).

The finest levels with `k = 3` need several GB of memory per process. The submarine example took
about two hours with 8 threads on a workstation.
