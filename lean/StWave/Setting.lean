import StWave.Basic

/-!
# The abstract setting (ALL ASSUMPTIONS LIVE IN THIS FILE)

This file contains every assumption that the formalisation of Sections 4 and 5
(stability and error analysis) of `st_article.tex` relies on. Nothing here is proven;
everything in the other files is.

Modelling:
* `X`  : `ℝ^{d+1}`-valued functions `U = (u, ρ)` on the active mesh `E(Q^h)` that are
         piecewise smooth (contains `W_h`, `e^{-αt} W_h`, `Π_t(e^{-αt} W_h)`, `U^e`),
* `Bs` : scalar functions on the lateral boundary `∂_s Q^h`,
* `Ts` : `ℝ^{d+1}`-valued functions at fixed time levels.

Time slabs are indexed by `n = 0, …, N-1` (the paper uses `1, …, N`): slab `n` is
`(t_n, t_{n+1}]`. All slab-wise objects are indexed by `ℕ`; only `n < N` is ever summed.
-/

namespace StWave

open Finset

/-- The constants on which all derived constants are allowed to depend
("`≲`" hides exactly functions of these). -/
structure Consts where
  /-- one generic constant for all primitive inequalities (shape regularity,
  quasi-uniformity, polynomial degrees, `γ_J⁻¹`, `‖w‖_∞`, `M_1`, the geometry) -/
  C : ℝ
  /-- Nitsche parameter `γ_N` -/
  γN : ℝ
  /-- the constant `c_Δ` of `ass:ref` -/
  cΔ : ℝ
  hC : 1 ≤ C
  hγN : 0 < γN
  hcΔ : 1 ≤ cΔ

variable (P : Consts) (X Bs Ts : Type*)
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

/-- The abstract unfitted space-time setting for the first-order wave system. -/
structure Setting where
  /- ### discretisation and problem parameters -/
  N : ℕ
  h : ℝ
  τ : ℝ        -- Δt
  divInf : ℝ   -- |div w|_∞
  wW : ℝ       -- ‖w‖_{W^{1,∞}}
  h_pos : 0 < h
  τ_pos : 0 < τ
  /-- `h ≤ 1` (used in `lem:LLh`, `lem:symtest2`, `lem:testbound`) -/
  h_le_one : h ≤ 1
  /-- `Δt ≤ 1` (used in `eq:VDelta`) -/
  τ_le_one : τ ≤ 1
  /-- `ass:ref`: `c_Δ⁻¹ h ≤ Δt ≤ c_Δ h` -/
  h_le_τ : h ≤ P.cΔ * τ
  τ_le_h : τ ≤ P.cΔ * h
  divInf_nonneg : 0 ≤ divInf
  wW_nonneg : 0 ≤ wW
  /- ### spaces -/
  /-- the discrete space `W_h` -/
  Wh : Submodule ℝ X
  /-- elementwise polynomials in space and time, `(W_{DG}^{n,k})^{d+1}` -/
  Wd : Submodule ℝ X
  /-- functions that are elementwise polynomials of degree `k_s` in space at every fixed
  time (no condition in time), cf. `eq:patch` and the last statement of `lem:trace` -/
  Ws : Submodule ℝ X
  Wh_le_Wd : Wh ≤ Wd
  Wd_le_Ws : Wd ≤ Ws
  /- ### operators -/
  /-- the full operator `L = D_t + A` -/
  L : X →ₗ[ℝ] X
  /-- `∂_t` -/
  dt : X →ₗ[ℝ] X
  /-- `U ↦ w_1·∇U + AU` (the function `W` in the proofs of `lem:LLh`, `lem:testbound`) -/
  Wop : X →ₗ[ℝ] X
  /-- `U ↦ (w - w_1)·∇U` -/
  Rw : X →ₗ[ℝ] X
  /-- the Oswald operator `𝒪_h`, `lem:osw` -/
  Osw : X →ₗ[ℝ] X
  /-- `L = ∂_t + w·∇ + A = ∂_t + (w_1·∇ + A) + (w - w_1)·∇` -/
  L_eq : ∀ u, L u = dt u + Wop u + Rw u
  /-- the trace of the component `ρ` on `∂_s Q^h` -/
  trρ : X →ₗ[ℝ] Bs
  /-- the trace of `u·n` on `∂_s Q^h` -/
  trn : X →ₗ[ℝ] Bs
  /-- `bot n U = U_+(t_n)`: trace at the bottom of slab `n` -/
  bot : ℕ → X →ₗ[ℝ] Ts
  /-- `top n U = U_-(t_{n+1})`: trace at the top of slab `n` -/
  top : ℕ → X →ₗ[ℝ] Ts
  dt_mem : ∀ u, u ∈ Wh → dt u ∈ Wh
  Wop_mem : ∀ u, u ∈ Wh → Wop u ∈ Wd
  Osw_mem : ∀ w, w ∈ Wd → Osw w ∈ Wh
  /- ### inner products -/
  /-- `(·,·)_{Q^{h,n}}` (discrete physical part of slab `n`) -/
  Q : ℕ → SemiIP X
  /-- `(·,·)_{E(Q^{h,n})}` (full active prisms of slab `n`) -/
  E : ℕ → SemiIP X
  /-- `(∇·,∇·)_{E(Q^{h,n})}` -/
  Eg : ℕ → SemiIP X
  /-- `j_h^n(·,·)`, `eq:J` (including the weight `γ_J h⁻¹`) -/
  j : ℕ → SemiIP X
  /-- `j_h^n(∇·,∇·)` -/
  jg : ℕ → SemiIP X
  /-- `(·,·)_{∂_s Q^{h,n}}` for the full vector `U` -/
  bd : ℕ → SemiIP X
  /-- `(·,·)_{∂_s Q^{h,n}}` for scalar functions -/
  Γ : ℕ → SemiIP Bs
  /-- `(·,·)_{Ω^h(t_k)}` -/
  Om : ℕ → SemiIP Ts
  /-- `(div w ·,·)_{Q^{h,n}}` -/
  Qd : ℕ → X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  /-- the geometric mismatch `∫_{I_n} ∫_{∂Ω^h(t)} β_n U·V ds dt`, `eq:mismatchid` -/
  Mβ : ℕ → X →ₗ[ℝ] X →ₗ[ℝ] ℝ
  /- ### elementary relations -/
  /-- `Q^{h,n} ⊆ E(Q^{h,n})` -/
  Q_le_E : ∀ n u, Q n u u ≤ E n u u
  /-- `|ρ| ≤ |U|` -/
  trρ_le : ∀ n u, Γ n (trρ u) (trρ u) ≤ bd n u u
  /-- `|u·n| ≤ |U|` -/
  trn_le : ∀ n u, Γ n (trn u) (trn u) ≤ bd n u u
  /-- `|(div w U, V)| ≤ |div w|_∞ ‖U‖ ‖V‖` -/
  Qd_le : ∀ n u v, |Qd n u v| ≤ divInf * √(Q n u u) * √(Q n v v)
  /- ### integration by parts and geometric mismatch, `lem:skew`, `lem:mismatch` -/
  /-- Space-time integration by parts on `Q^{h,n}` for `D_t` (first display in the proof of
  `lem:mismatch`) together with `lem:skew` for `A`, integrated over `I_n`. -/
  ibp : ∀ n u v,
    Q n (L u) v = -Q n u (L v) - Qd n u v
      + Om (n + 1) (top n u) (top n v) - Om n (bot n u) (bot n v)
      + Γ n (trρ u) (trn v) + Γ n (trn u) (trρ v) + Mβ n u v
  /-- `eq:mismatch`: `‖β_n‖_∞ ≤ C_geo (h + Δt)(1 + ‖w‖_{W^{1,∞}})` -/
  mis_le : ∀ n u v,
    |Mβ n u v| ≤ P.C * (h + τ) * (1 + wW) * √(bd n u u) * √(bd n v v)
  /- ### inequalities on full prisms -/
  /-- trace inequality in time on the prisms of `E(Q^{h,n})` (used for `eq:gp2` and for
  the smooth function `V_Δ` in `lem:symtest2`) -/
  trace_time : ∀ n v,
    Om n (bot n v) (bot n v) + Om (n + 1) (top n v) (top n v)
      ≤ P.C * (τ⁻¹ * E n v v + τ * E n (dt v) (dt v))
  /-- `eq:trace1`: cut trace inequality on the lateral boundary -/
  trace1 : ∀ n u, bd n u u ≤ P.C * (h⁻¹ * E n u u + h * Eg n u u)
  /-- `eq:gp3`, temporal part: inverse inequality in time -/
  inv_time : ∀ n u, u ∈ Wh → τ ^ 2 * E n (dt u) (dt u) ≤ P.C * E n u u
  /-- `eq:gp3`, spatial part: inverse inequality in space (elementwise at fixed time,
  `eq:VDelta2`) -/
  inv_space : ∀ n v, v ∈ Ws → h ^ 2 * Eg n v v ≤ P.C * E n v v
  /-- `|LV| ≲ |∂_t V| + (1 + ‖w‖_∞)|∇V|` -/
  L_le : ∀ n v, Q n (L v) (L v) ≤ P.C * (E n (dt v) (dt v) + Eg n v v)
  /-- `‖w - w_1‖_∞ ≲ h^{1/2}`, `def:Lh` -/
  Rw_le : ∀ n u, E n (Rw u) (Rw u) ≤ P.C * h * Eg n u u
  /- ### Ghost penalty -/
  /-- `eq:gp1` -/
  gp1 : ∀ n u, u ∈ Wh → E n u u ≤ P.C * (h * j n u u + Q n u u)
  /-- `eq:gp4`, temporal part -/
  gp4_t : ∀ n u, u ∈ Wh → τ ^ 2 * j n (dt u) (dt u) ≤ P.C * j n u u
  /-- `eq:gp4`, spatial part -/
  gp4_x : ∀ n u, u ∈ Wh → h ^ 2 * jg n u u ≤ P.C * j n u u
  /-- `eq:patch` -/
  patch : ∀ n v, v ∈ Ws → j n v v ≤ P.C * h⁻¹ * E n v v
  /-- `eq:osw` -/
  osw : ∀ n w, w ∈ Wd → E n (w - Osw w) (w - Osw w) ≤ P.C * h * j n w w
  /-- the product rule for the patch jump in the proof of `lem:coef`:
  `j(W,W) ≲ ‖w_1‖_∞² j(∇U,∇U) + γ_J h⁻¹ h² M_1² ‖∇U‖²_E` -/
  coef : ∀ n u, u ∈ Wh → j n (Wop u) (Wop u) ≤ P.C * (jg n u u + h * Eg n u u)

namespace Setting

variable {P X Bs Ts} (S : Setting P X Bs Ts)

/-! ### Derived notation -/

/-- the discrete operator `L_h = ∂_t + 𝒪_h(w_1·∇ + A)`, `def:Lh` -/
def Lh : X →ₗ[ℝ] X := S.dt + S.Osw ∘ₗ S.Wop

/-- the trace from the previous slab at `t_n` (`0` for `n = 0`) -/
def prev : ℕ → X →ₗ[ℝ] Ts
  | 0 => 0
  | n + 1 => S.top n

/-- temporal jump at `t_n`: `[U]^n = U_+^n - U_-^n` for `n ≥ 1` and `U_+^0` for `n = 0` -/
def tjump (n : ℕ) : X →ₗ[ℝ] Ts := S.bot n - S.prev n

/-- `‖U‖²_{Q^h}` -/
def nQ (u : X) : ℝ := ∑ n ∈ range S.N, S.Q n u u
/-- `‖U‖²_{E(Q^h)}` -/
def nE (u : X) : ℝ := ∑ n ∈ range S.N, S.E n u u
/-- `‖∇U‖²_{E(Q^h)}` -/
def gE (u : X) : ℝ := ∑ n ∈ range S.N, S.Eg n u u
/-- `J(U,U)` -/
def Jh (u : X) : ℝ := ∑ n ∈ range S.N, S.j n u u
/-- `‖U‖²_{∂_s Q^h}` -/
def nbd (u : X) : ℝ := ∑ n ∈ range S.N, S.bd n u u
/-- `‖ρ‖²_{∂_s Q^h}` -/
def nΓ (u : X) : ℝ := ∑ n ∈ range S.N, S.Γ n (S.trρ u) (S.trρ u)
/-- `⟦U⟧² = ∑_{n=1}^{N-1} ‖[U]^n‖² + ‖U_+^0‖² + ‖U_-^N‖²` -/
def jn2 (u : X) : ℝ :=
  ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.tjump n u) + S.Om S.N (S.prev S.N u) (S.prev S.N u)
/-- `∑_{n=1}^N ‖U_-^n‖²_{Ω^h(t_n)}` -/
def TT (u : X) : ℝ := ∑ n ∈ range S.N, S.Om (n + 1) (S.top n u) (S.top n u)

/-- `𝒩(U) = ⟦U⟧² + ‖U‖²_{Q^h} + γ_N ‖ρ‖²_{∂_s Q^h} + J(U,U)` (proof of `thm:infsup`) -/
def cj2 (u : X) : ℝ := S.jn2 u + S.nQ u + P.γN * S.nΓ u + S.Jh u
/-- `|||U|||²`, `eq:tnorm` -/
def tn2 (u : X) : ℝ := S.h * S.nQ (S.L u) + S.nQ u + S.jn2 u + P.γN * S.nΓ u
/-- `|||U|||_j²` -/
def tnj2 (u : X) : ℝ := S.tn2 u + S.Jh u
/-- `|||U|||_*²`, `eq:starnorm` -/
noncomputable def tnstar2 (u : X) : ℝ := S.tn2 u + S.h⁻¹ * S.nE u + S.h * S.gE u + S.TT u

/-! ### The bilinear forms of the method -/

/-- `N_h(U,V) = -(ρ, v·n)_{∂_s Q^h} + γ_N (ρ, q)_{∂_s Q^h}`, `eq:Nh` -/
def Nb (u v : X) : ℝ :=
  ∑ n ∈ range S.N, (-S.Γ n (S.trρ u) (S.trn v) + P.γN * S.Γ n (S.trρ u) (S.trρ v))
/-- `B_h`, `eq:Bh` -/
def Bh (u v : X) : ℝ :=
  ∑ n ∈ range S.N, S.Q n (S.L u) v + ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.bot n v)
    + S.Nb u v
/-- `J(U,V)`, `eq:J` -/
def Jb (u v : X) : ℝ := ∑ n ∈ range S.N, S.j n u v
/-- `B_h + J` -/
def BJ (u v : X) : ℝ := S.Bh u v + S.Jb u v
/-- `B_mc`, `eq:Bmc` -/
def Bmc (u v : X) : ℝ :=
  -(∑ n ∈ range S.N, S.Q n u (S.L v)) - ∑ n ∈ range S.N, S.Qd n u v
    - ∑ n ∈ range S.N, S.Om n (S.prev n u) (S.tjump n v)
    + S.Om S.N (S.prev S.N u) (S.prev S.N v)
    + ∑ n ∈ range S.N, (S.Γ n (S.trn u) (S.trρ v) + P.γN * S.Γ n (S.trρ u) (S.trρ v))

/-- `f_h`, `eq:fh`, for the data `F^e`, `U_0^e`, `ρ_D^h` -/
def fh (Fe : X) (U0 : Ts) (ρD : Bs) (v : X) : ℝ :=
  ∑ n ∈ range S.N, S.Q n Fe v + S.Om 0 U0 (S.bot 0 v)
    + ∑ n ∈ range S.N, (-S.Γ n ρD (S.trn v) + P.γN * S.Γ n ρD (S.trρ v))

/-- the datum mismatch functional `E_D`, `eq:consist`, for `δ = ρ^e - ρ_D^h` -/
def ED (δ : Bs) (v : X) : ℝ :=
  ∑ n ∈ range S.N, (-S.Γ n δ (S.trn v) + P.γN * S.Γ n δ (S.trρ v))

/-- `‖δ‖²_{∂_s Q^h}` for a scalar function `δ` on the lateral boundary -/
def nδ (δ : Bs) : ℝ := ∑ n ∈ range S.N, S.Γ n δ δ

end Setting

/-! ### The exponential weight and the temporal `L²` projection -/

/-- Constants of the exponential weight. -/
structure WConsts where
  /-- the weighting parameter `α` -/
  α : ℝ
  /-- lower bound `e^{-α T}` of the weight -/
  c0 : ℝ
  /-- slab-wise comparison constant (`e^{α Δt} ≤ 2` in `lem:symtest`) -/
  Cφ : ℝ
  /-- the commutator constant `C(α)` of `eq:commutator` (squared) -/
  Cs : ℝ
  hc0 : 0 < c0
  hCφ : 1 ≤ Cφ
  hCs : 1 ≤ Cs

/-- The temporal weight `φ = e^{-α t}`, represented by the multiplication operator
`H : U ↦ φ^{1/2} U`; `M = H ∘ H` is multiplication by `φ`.
`lo n = inf_{I_n} φ`, `hi n = sup_{I_n} φ`, `phi k = φ(t_k)`.
Every field is a property of multiplication by a positive function of `t` only with
`φ' = -α φ`, `c0 ≤ φ ≤ 1` and `sup_{I_n} φ ≤ Cφ inf_{I_n} φ`. -/
structure Weight {P : Consts} {X Bs Ts : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]
    (S : Setting P X Bs Ts) (Wc : WConsts) where
  /-- `U ↦ φ^{1/2} U` -/
  H : X →ₗ[ℝ] X
  /-- `a ↦ φ^{1/2} a` on the lateral boundary -/
  Hb : Bs →ₗ[ℝ] Bs
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  phi : ℕ → ℝ
  c0_le_lo : ∀ n, Wc.c0 ≤ lo n
  lo_le_hi : ∀ n, lo n ≤ hi n
  hi_le : ∀ n, hi n ≤ Wc.Cφ * lo n
  hi_le_one : ∀ n, hi n ≤ 1
  c0_le_phi : ∀ n, Wc.c0 ≤ phi n
  phi_le_one : ∀ n, phi n ≤ 1
  /-- `φ^{1/2} U` is still a piecewise polynomial in space -/
  H_mem : ∀ u, u ∈ S.Wh → H u ∈ S.Ws
  /- `φ` commutes with traces -/
  trρ_H : ∀ u, S.trρ (H u) = Hb (S.trρ u)
  trn_H : ∀ u, S.trn (H u) = Hb (S.trn u)
  bot_M : ∀ n u, S.bot n (H (H u)) = phi n • S.bot n u
  top_M : ∀ n u, S.top n (H (H u)) = phi (n + 1) • S.top n u
  /-- product rule: `L(φ U) = φ L U - α φ U` (only `∂_t` acts on the weight) -/
  L_M : ∀ u, S.L (H (H u)) = H (H (S.L u)) - Wc.α • H (H u)
  /- `φ^{1/2}` is a symmetric multiplier -/
  Q_symm : ∀ n u v, S.Q n (H u) v = S.Q n u (H v)
  j_symm : ∀ n u v, S.j n (H u) v = S.j n u (H v)
  Γ_symm : ∀ n a b, S.Γ n (Hb a) b = S.Γ n a (Hb b)
  Qd_symm : ∀ n u v, S.Qd n (H u) v = S.Qd n u (H v)
  Mβ_symm : ∀ n u v, S.Mβ n (H u) v = S.Mβ n u (H v)
  /- `inf_{I_n} φ ≤ φ ≤ sup_{I_n} φ` on slab `n` -/
  Q_lo : ∀ n u, lo n * S.Q n u u ≤ S.Q n (H u) (H u)
  j_lo : ∀ n u, lo n * S.j n u u ≤ S.j n (H u) (H u)
  Γ_lo : ∀ n a, lo n * S.Γ n a a ≤ S.Γ n (Hb a) (Hb a)
  Q_hi : ∀ n u, S.Q n (H u) (H u) ≤ hi n * S.Q n u u
  E_hi : ∀ n u, S.E n (H u) (H u) ≤ hi n * S.E n u u
  j_hi : ∀ n u, S.j n (H u) (H u) ≤ hi n * S.j n u u
  Γ_hi : ∀ n a, S.Γ n (Hb a) (Hb a) ≤ hi n * S.Γ n a a

/-- The exponential weight together with the temporal `L²` projection `Π_t`, i.e. the test
function `Π_t(e^{-α t} U)` and the remainder `V_Δ = (Id - Π_t)(e^{-α t} U)` of
`lem:symtest2`. -/
structure ExpWeight {P : Consts} {X Bs Ts : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]
    (S : Setting P X Bs Ts) (Wc : WConsts) extends Weight S Wc where
  /-- `U ↦ Π_t(φ U)` -/
  Pw : X →ₗ[ℝ] X
  Pw_mem : ∀ u, u ∈ S.Wh → Pw u ∈ S.Wh
  /-- `V_Δ = (Id - Π_t)(φ U)` is a piecewise polynomial in space (`Π_t` acts in time only),
  cf. `eq:VDelta2`, `eq:VDelta3` -/
  r_mem : ∀ u, u ∈ S.Wh → H (H u) - Pw u ∈ S.Ws
  /-- `eq:commutator`, first estimate (squared) -/
  superapprox : ∀ n u, u ∈ S.Wh →
    S.E n (H (H u) - Pw u) (H (H u) - Pw u) ≤ Wc.Cs * S.τ ^ 2 * S.E n u u
  /-- `eq:commutator`, second estimate (squared) -/
  superapprox_dt : ∀ n u, u ∈ S.Wh →
    S.E n (S.dt (H (H u) - Pw u)) (S.dt (H (H u) - Pw u))
      ≤ Wc.Cs * S.τ ^ 2 * (S.E n (S.dt u) (S.dt u) + S.E n u u)

/-! ### Exact solution, discrete solution and interpolant -/

/-- The data of the error analysis (Section 5). `ue` is the extended exact solution `U^e`
(`sec:datum`), `uh` the discrete solution, `Ih = Π^k U^e` the interpolant of `lem:interp`.
`Usq = ‖U^e‖²_{H^r(E(Q^h))}`, `r = max(k_s,k_t) + 2`; `Ci` is the interpolation constant. -/
structure ErrorData {P : Consts} {X Bs Ts : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]
    (S : Setting P X Bs Ts) where
  ue : X
  uh : X
  Ih : X
  /-- `F^e = L U^e` -/
  Fe : X
  /-- `U_0^e = U^e(·,0)` -/
  U0 : Ts
  /-- the boundary datum `ρ_D^h` -/
  ρD : Bs
  /-- there is at least one time slab -/
  N_pos : 0 < S.N
  uh_mem : uh ∈ S.Wh
  Ih_mem : Ih ∈ S.Wh
  /-- `L U^e = F^e` on `Q^h ⊆ U` -/
  pde : S.L ue = Fe
  /-- `U^e` is continuous across the slab boundaries -/
  cont : ∀ n, S.bot (n + 1) ue = S.top n ue
  /-- `U^e(·,0) = U_0^e` -/
  init : S.bot 0 ue = U0
  /-- the discrete problem `eq:disc` -/
  disc : ∀ v, v ∈ S.Wh → S.BJ uh v = S.fh Fe U0 ρD v
  /-- polynomial degrees -/
  ks : ℕ
  kt : ℕ
  /-- the order `m` of `ass:datum` -/
  m : ℕ
  Ci : ℝ
  /-- the constant `C_D` of `ass:datum` -/
  CD : ℝ
  Usq : ℝ
  hCi : 0 ≤ Ci
  hUsq : 0 ≤ Usq
  /-- `ass:datum`, `eq:assdatum` (squared) -/
  datum : S.nδ (S.trρ ue - ρD) ≤ CD ^ 2 * S.h ^ (2 * m)
  /-- `eq:int1` with `(l_t, l_s) = (0, 0)` (squared) -/
  i_L2 : S.nE (ue - Ih) ≤ Ci * (S.τ ^ (2 * kt + 2) + S.h ^ (2 * ks + 2)) * Usq
  /-- `eq:int1` with `(l_t, l_s) = (1, 0)` (squared) -/
  i_dt : S.nE (S.dt (ue - Ih)) ≤ Ci * (S.τ ^ (2 * kt) + S.h ^ (2 * ks + 2)) * Usq
  /-- `eq:int1` with `(l_t, l_s) = (0, 1)` (squared) -/
  i_grad : S.gE (ue - Ih) ≤ Ci * (S.τ ^ (2 * kt + 2) + S.h ^ (2 * ks)) * Usq
  /-- `eq:int4` (squared, summed over the slabs) -/
  i_time : ∑ n ∈ range S.N, (S.Om n (S.bot n (ue - Ih)) (S.bot n (ue - Ih))
      + S.Om (n + 1) (S.top n (ue - Ih)) (S.top n (ue - Ih)))
    ≤ Ci * (S.τ ^ (2 * kt + 1) + S.τ⁻¹ * S.h ^ (2 * ks + 2)) * Usq
  /-- `eq:int5` (squared) -/
  i_J : S.Jh Ih ≤ Ci * S.h ^ (2 * ks + 1) * Usq

end StWave
