import StWave.ResTest

/-!
# `lem:testbound` (second estimate) and `thm:infsup`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

/-- **Unique solvability in finite dimensions**: a bilinear form with trivial left kernel
yields a unique solution for every right hand side. -/
theorem existsUnique_of_ker_trivial {W : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hker : ∀ u, (∀ v, B u v = 0) → u = 0) (f : W →ₗ[ℝ] ℝ) :
    ∃! u, ∀ v, B u v = f v := by
  have hinj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    exact hker u fun v => by rw [hu]; rfl
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).1 hinj
  obtain ⟨u, hu⟩ := hsurj f
  refine ⟨u, fun v => by rw [hu], fun u' hu' => hinj ?_⟩
  ext v
  rw [hu' v, hu]

namespace Weight

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Wt : Weight S Wc)

/-! ### multiplication by `e^{-αt}` is a contraction -/

theorem hi_sq_le (n : ℕ) : Wt.hi n * Wt.hi n ≤ 1 := by
  have h0 := (Wt.hi_pos n).le; have h1 := Wt.hi_le_one n
  nlinarith

theorem phi_sq_le (k : ℕ) : Wt.phi k ^ 2 ≤ 1 := by
  have h0 := (Wt.phi_pos k).le; have h1 := Wt.phi_le_one k
  nlinarith

theorem Q_M_le (n : ℕ) (u : X) : S.Q n (Wt.M u) (Wt.M u) ≤ S.Q n u u := by
  have h0 := (Wt.hi_pos n).le; have hQ := (S.Q n).nonneg u
  have a1 := Wt.Q_hi n (Wt.H u)
  have a2 := mul_le_mul_of_nonneg_left (Wt.Q_hi n u) h0
  have a3 := mul_le_mul_of_nonneg_right (Wt.hi_sq_le n) hQ
  rw [M_apply]; linarith

theorem j_M_le (n : ℕ) (u : X) : S.j n (Wt.M u) (Wt.M u) ≤ S.j n u u := by
  have h0 := (Wt.hi_pos n).le; have hQ := (S.j n).nonneg u
  have a1 := Wt.j_hi n (Wt.H u)
  have a2 := mul_le_mul_of_nonneg_left (Wt.j_hi n u) h0
  have a3 := mul_le_mul_of_nonneg_right (Wt.hi_sq_le n) hQ
  rw [M_apply]; linarith

theorem Γ_M_le (n : ℕ) (u : X) :
    S.Γ n (S.trρ (Wt.M u)) (S.trρ (Wt.M u)) ≤ S.Γ n (S.trρ u) (S.trρ u) := by
  have h0 := (Wt.hi_pos n).le; have hQ := (S.Γ n).nonneg (S.trρ u)
  have a1 := Wt.Γ_hi n (Wt.Hb (S.trρ u))
  have a2 := mul_le_mul_of_nonneg_left (Wt.Γ_hi n (S.trρ u)) h0
  have a3 := mul_le_mul_of_nonneg_right (Wt.hi_sq_le n) hQ
  rw [M_apply, Wt.trρ_H, Wt.trρ_H]; linarith

theorem nQ_M_le (u : X) : S.nQ (Wt.M u) ≤ S.nQ u := sum_le_sum fun n _ => Wt.Q_M_le n u
theorem Jh_M_le (u : X) : S.Jh (Wt.M u) ≤ S.Jh u := sum_le_sum fun n _ => Wt.j_M_le n u
theorem nΓ_M_le (u : X) : S.nΓ (Wt.M u) ≤ S.nΓ u := sum_le_sum fun n _ => Wt.Γ_M_le n u

/-- `⟦U e^{-αt}⟧ ≤ ⟦U⟧` (proof of `lem:testbound` (iv)) -/
theorem jn2_M_le (u : X) : S.jn2 (Wt.M u) ≤ S.jn2 u := by
  unfold Setting.jn2
  simp only [M_apply, Wt.tjump_M, Wt.prev_M, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine add_le_add (sum_le_sum fun n _ => ?_) ?_
  · have := mul_le_mul_of_nonneg_right (Wt.phi_sq_le n) ((S.Om n).nonneg (S.tjump n u))
    nlinarith
  · have := mul_le_mul_of_nonneg_right (Wt.phi_sq_le S.N)
      ((S.Om S.N).nonneg (S.prev S.N u))
    nlinarith

/-- `|||U e^{-αt}|||_j² ≤ 2 (1 + α²) |||U|||_j²` (proof of `lem:testbound` (iii)) -/
theorem tnj2_M_le (u : X) : S.tnj2 (Wt.M u) ≤ (2 + 2 * Wc.α ^ 2) * S.tnj2 u := by
  have hh := S.h_pos; have hγ := P.hγN
  have hq := S.nQ_nonneg u
  have e : S.L (Wt.M u) = Wt.M (S.L u) + (-Wc.α) • Wt.M u := by
    simp only [M_apply]
    rw [Wt.L_M, neg_smul, sub_eq_add_neg]
  have a1 := S.nQ_add_le (Wt.M (S.L u)) ((-Wc.α) • Wt.M u)
  rw [← e, S.nQ_smul] at a1
  have a2 := Wt.nQ_M_le (S.L u)
  have a3 := Wt.nQ_M_le u
  have a4 := mul_le_mul_of_nonneg_left a3 (sq_nonneg Wc.α)
  have a5 : S.h * S.nQ (S.L (Wt.M u)) ≤ 2 * (S.h * S.nQ (S.L u)) + 2 * Wc.α ^ 2 * S.nQ u := by
    have b1 : S.nQ (S.L (Wt.M u)) ≤ 2 * S.nQ (S.L u) + 2 * Wc.α ^ 2 * S.nQ u := by
      have : (-Wc.α) ^ 2 = Wc.α ^ 2 := by ring
      rw [this] at a1
      linarith
    have b2 := mul_le_mul_of_nonneg_left b1 hh.le
    have b3 : S.h * (2 * Wc.α ^ 2 * S.nQ u) ≤ 1 * (2 * Wc.α ^ 2 * S.nQ u) :=
      mul_le_mul_of_nonneg_right S.h_le_one (by positivity)
    linarith
  have a6 := Wt.jn2_M_le u
  have a7 := mul_le_mul_of_nonneg_left (Wt.nΓ_M_le u) hγ.le
  have a8 := Wt.Jh_M_le u
  have p1 := S.jn2_nonneg u; have p2 := S.nΓ_nonneg u; have p3 := S.Jh_nonneg u
  have p4 := S.nQ_nonneg (S.L u)
  have p5 : 0 ≤ S.h * S.nQ (S.L u) := by positivity
  have p6 : 0 ≤ P.γN * S.nΓ u := by positivity
  have p7 : 0 ≤ Wc.α ^ 2 := sq_nonneg _
  unfold Setting.tnj2 Setting.tn2 at ⊢
  nlinarith [mul_nonneg p7 p5, mul_nonneg p7 p1, mul_nonneg p7 p6, mul_nonneg p7 p3]

end Weight

namespace ExpWeight

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Ew : ExpWeight S Wc)

/-! ### `lem:testbound`, second estimate -/

/-- constant for `|||V_Δ|||_j² ≲ C(α)(1 + γ_N) |||U|||_j²` -/
def KtR (P : Consts) (Wc : WConsts) : ℝ :=
  (KrL P Wc + Kr1 P Wc + 2 * Krt P Wc + P.γN * Krb P Wc + Krg P Wc) * P.C

theorem KtR_pos (P : Consts) (Wc : WConsts) : 0 < KtR P Wc := by
  have := KrL_pos P Wc; have := Kr1_pos P Wc; have := Krt_pos P Wc; have := Krb_pos P Wc
  have := Krg_pos P Wc; have := P.C_pos; have := P.hγN
  unfold KtR; positivity

theorem tnj2_r_le {u : X} (hu : u ∈ S.Wh) : S.tnj2 (Ew.r u) ≤ KtR P Wc * S.tnj2 u := by
  have hh := S.h_pos; have hγ := P.hγN; have hC := P.C_pos
  have hKrL := KrL_pos P Wc; have hKr1 := Kr1_pos P Wc; have hKrt := Krt_pos P Wc
  have hKrb := Krb_pos P Wc; have hKrg := Krg_pos P Wc
  have he := S.nE_nonneg u
  have hhe : S.h * S.nE u ≤ S.nE u := mul_le_of_le_one_left he S.h_le_one
  -- residual
  have i3 : S.h * S.nQ (S.L (Ew.r u)) ≤ KrL P Wc * S.nE u := by
    have a1 := Ew.nQL_r_le hu
    have a2 : S.h * S.nQ (S.L (Ew.r u)) ≤ S.nQ (S.L (Ew.r u)) :=
      mul_le_of_le_one_left (S.nQ_nonneg _) S.h_le_one
    linarith
  -- `L²`
  have i2 : S.nQ (Ew.r u) ≤ Kr1 P Wc * S.nE u := by
    have a1 := (S.nQ_le_nE (Ew.r u)).trans (Ew.nE_r_le hu)
    have a2 : S.h ^ 2 * S.nE u ≤ S.nE u := mul_le_of_le_one_left he S.h_sq_le_one
    have a3 := mul_le_mul_of_nonneg_left a2 hKr1.le
    linarith
  -- jumps
  have i4 : S.jn2 (Ew.r u) ≤ 2 * Krt P Wc * S.nE u := by
    have a1 := S.jn2_le_traces (Ew.r u)
    have a2 := Ew.tr_r_le hu
    have a3 := mul_le_mul_of_nonneg_left hhe hKrt.le
    linarith
  -- boundary
  have i5 : P.γN * S.nΓ (Ew.r u) ≤ P.γN * Krb P Wc * S.nE u := by
    have a1 := (S.nΓ_le_nbd (Ew.r u)).trans (Ew.nbd_r_le hu)
    have a2 := mul_le_mul_of_nonneg_left hhe hKrb.le
    have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) hγ.le
    linarith
  -- ghost penalty
  have i1 : S.Jh (Ew.r u) ≤ Krg P Wc * S.nE u := by
    have a1 := Ew.Jh_r_le hu
    have a2 := mul_le_mul_of_nonneg_left hhe hKrg.le
    linarith
  have hE : S.nE u ≤ P.C * S.tnj2 u := by
    have a1 := S.nE_le' hu
    have a2 := mul_le_mul_of_nonneg_left ((S.nQ_Jh_le_cj2 u).trans (S.cj2_le_tnj2 u)) hC.le
    linarith
  have hsum : S.tnj2 (Ew.r u)
      ≤ (KrL P Wc + Kr1 P Wc + 2 * Krt P Wc + P.γN * Krb P Wc + Krg P Wc) * S.nE u := by
    unfold Setting.tnj2 Setting.tn2; linarith
  have := mul_le_mul_of_nonneg_left hE
    (by positivity : 0 ≤ KrL P Wc + Kr1 P Wc + 2 * Krt P Wc + P.γN * Krb P Wc + Krg P Wc)
  unfold KtR; linarith

/-- constant of the second estimate of `lem:testbound`; `≲ 1 + α² + C(α)(1 + γ_N)` -/
def Ktw (P : Consts) (Wc : WConsts) : ℝ := 4 + 4 * Wc.α ^ 2 + 2 * KtR P Wc

theorem Ktw_pos (P : Consts) (Wc : WConsts) : 0 < Ktw P Wc := by
  have := KtR_pos P Wc; unfold Ktw; positivity

/-- **`lem:testbound`**, second estimate:
`|||Π_t(U e^{-αt})|||_j² ≲ (1 + α² + C(α)(1 + γ_N)) |||U|||_j²`. -/
theorem tnj2_Pw_le {u : X} (hu : u ∈ S.Wh) : S.tnj2 (Ew.Pw u) ≤ Ktw P Wc * S.tnj2 u := by
  have e : Ew.Pw u = Ew.toWeight.M u + (-1 : ℝ) • Ew.r u := by
    rw [Ew.Pw_eq]; simp [sub_eq_add_neg]
  have h1 := S.tnj2_add_le (Ew.toWeight.M u) ((-1 : ℝ) • Ew.r u)
  rw [← e, S.tnj2_smul] at h1
  have h2 := Ew.toWeight.tnj2_M_le u
  have h3 := Ew.tnj2_r_le hu
  unfold Ktw
  linarith

/-! ### `thm:infsup` -/

/-- the constant `C = 4 (1/4 + C^B)` in the supremizer `Ṽ(U)` -/
noncomputable def Ksup (P : Consts) : ℝ := 1 + 4 * P.KB

/-- the constant `M²` with `|||Ṽ(U)|||_j² ≤ M² |||U|||_j²` -/
noncomputable def Msq (P : Consts) (Wc : WConsts) : ℝ :=
  2 * Ksup P ^ 2 * Ktw P Wc + 2 * P.Kty

/-- the constant `c'` with `(B_h + J)(U, Ṽ) ≥ c' e^{-αT} |||U|||_j²` -/
noncomputable def cst (P : Consts) : ℝ := 1 / (16 * (P.KL + 1))

theorem Ksup_pos (P : Consts) : 0 < Ksup P := by have := P.KB_pos; unfold Ksup; positivity
theorem Msq_pos (P : Consts) (Wc : WConsts) : 0 < Msq P Wc := by
  have := Ksup_pos P; have := Ktw_pos P Wc; have := P.Kty_pos; unfold Msq; positivity
theorem cst_pos (P : Consts) : 0 < cst P := by have := P.KL_pos; unfold cst; positivity

/-- The standing assumptions of `thm:infsup`: `α` as in `lem:symtest2` (or larger), and
`h ≤ h_0` in the form of the two smallness conditions that the proofs of
`lem:symtest2` and `thm:infsup` use. See `small_of_h_le` for an explicit `h_0`. -/
structure Small (S : Setting P X Bs Ts) (Wc : WConsts) : Prop where
  /-- the choice of `α` in `lem:symtest2` -/
  hα : S.divInf + S.Ct Wc + 2 ≤ Wc.α
  /-- Step 3 of `lem:symtest2` -/
  h1 : Ka P Wc * √S.h + Kb S Wc * Wc.c0⁻¹ * S.h ≤ Wc.c0 / 4
  /-- `C h^{1/2} ≤ e^{-αT}/8` in the proof of `thm:infsup` -/
  h2 : Ksup P * √S.h ≤ Wc.c0 / 8

include Ew in
/-- The smallness conditions hold for `h ≤ h_0 := e^{-2αT} / (64 K²)`,
`K = C_a + B + C`; in particular `h_0 ≃ e^{-2αT}` as claimed in `lem:symtest2`. -/
theorem small_of_h_le (hα : S.divInf + S.Ct Wc + 2 ≤ Wc.α)
    (hh0 : S.h ≤ Wc.c0 ^ 2 / (64 * (Ka P Wc + Kb S Wc + Ksup P) ^ 2)) : Small S Wc := by
  have hc0 := Wc.hc0; have hc1 := Ew.toWeight.c0_le_one
  have hKa := Ka_pos P Wc; have hKb := Kb_pos S Wc; have hKs := Ksup_pos P
  have hKs1 : 1 ≤ Ksup P := by have := P.KB_pos; unfold Ksup; linarith
  set K := Ka P Wc + Kb S Wc + Ksup P with hK
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hh := S.h_pos
  have hsq : √S.h ≤ Wc.c0 / (8 * K) := by
    have e : Wc.c0 ^ 2 / (64 * K ^ 2) = (Wc.c0 / (8 * K)) ^ 2 := by field_simp; ring
    rw [e] at hh0
    calc √S.h ≤ √((Wc.c0 / (8 * K)) ^ 2) := Real.sqrt_le_sqrt hh0
      _ = Wc.c0 / (8 * K) := Real.sqrt_sq (by positivity)
  have hKsq : K * √S.h ≤ Wc.c0 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq hK0.le
    have e : K * (Wc.c0 / (8 * K)) = Wc.c0 / 8 := by field_simp
    linarith
  have hs0 : 0 ≤ √S.h := Real.sqrt_nonneg _
  refine ⟨hα, ?_, ?_⟩
  · have a1 : Ka P Wc * √S.h ≤ Wc.c0 / 8 := by
      have : Ka P Wc * √S.h ≤ K * √S.h := mul_le_mul_of_nonneg_right (by linarith) hs0
      linarith
    have a2 : Kb S Wc * Wc.c0⁻¹ * S.h ≤ Wc.c0 / 8 := by
      have b1 : Kb S Wc * Wc.c0⁻¹ * S.h
          ≤ Kb S Wc * Wc.c0⁻¹ * (Wc.c0 ^ 2 / (64 * (Ka P Wc + Kb S Wc + Ksup P) ^ 2)) :=
        mul_le_mul_of_nonneg_left hh0 (by positivity)
      have e : Kb S Wc * Wc.c0⁻¹ * (Wc.c0 ^ 2 / (64 * K ^ 2))
          = Wc.c0 / 8 * (Kb S Wc / (8 * K ^ 2)) := by field_simp; norm_num
      have b2 : Kb S Wc / (8 * K ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have b3 : Wc.c0 / 8 * (Kb S Wc / (8 * K ^ 2)) ≤ Wc.c0 / 8 * 1 :=
        mul_le_mul_of_nonneg_left b2 (by positivity)
      rw [← hK] at b1
      linarith
    linarith
  · have : Ksup P * √S.h ≤ K * √S.h := mul_le_mul_of_nonneg_right (by linarith) hs0
    linarith

include Ew in
/-- **Inf-sup stability, `thm:infsup`** (two-part form, squared norms).

For `α` as in `lem:symtest2` and `h ≤ h_0`, the supremizer
`Ṽ(U) = C Π_t(U e^{-αt}) + e^{-αT} h L_h U ∈ W_h` satisfies
`|||Ṽ(U)|||_j² ≤ M² |||U|||_j²` and `(B_h + J)(U, Ṽ(U)) ≥ c' e^{-αT} |||U|||_j²`.
`M²` and `c'` are functions of `P : Consts` and `Wc : WConsts` only. -/
theorem inf_sup (hS : Small S Wc) {u : X} (hu : u ∈ S.Wh) :
    ∃ v ∈ S.Wh, S.tnj2 v ≤ Msq P Wc * S.tnj2 u ∧ cst P * Wc.c0 * S.tnj2 u ≤ S.BJ u v := by
  have hc0 := Wc.hc0; have hc1 := Ew.toWeight.c0_le_one
  have hKs := Ksup_pos P; have hKL := P.KL_pos; have hh := S.h_pos
  have hs0 : 0 ≤ √S.h := Real.sqrt_nonneg _
  refine ⟨Ksup P • Ew.Pw u + Wc.c0 • (S.h • S.Lh u),
    S.Wh.add_mem (S.Wh.smul_mem _ (Ew.Pw_mem u hu))
      (S.Wh.smul_mem _ (S.Wh.smul_mem _ (S.Lh_mem hu))), ?_, ?_⟩
  · have h1 := S.tnj2_add_le (Ksup P • Ew.Pw u) (Wc.c0 • (S.h • S.Lh u))
    rw [S.tnj2_smul, S.tnj2_smul] at h1
    have h2 := mul_le_mul_of_nonneg_left (Ew.tnj2_Pw_le hu) (sq_nonneg (Ksup P))
    have h3 := S.tnj2_y_le hu
    have ht := S.tnj2_nonneg u
    have hy := S.tnj2_nonneg (S.h • S.Lh u)
    have h4 : Wc.c0 ^ 2 * S.tnj2 (S.h • S.Lh u) ≤ S.tnj2 (S.h • S.Lh u) :=
      mul_le_of_le_one_left hy (pow_le_one₀ hc0.le hc1)
    unfold Msq
    linarith
  · rw [S.BJ_add_right, S.BJ_smul_right, S.BJ_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (Ew.symtest2 hS.hα hS.h1 hu) hKs.le
    have h2 := mul_le_mul_of_nonneg_left (S.restest hu) hc0.le
    set l := S.h * S.nQ (S.Lh u) with hl
    have hl0 : 0 ≤ l := mul_nonneg hh.le (S.nQ_nonneg _)
    have hcj := S.cj2_nonneg u
    -- `C h^{3/2} ‖L_h U‖² ≤ e^{-αT}/8 · h ‖L_h U‖²`
    have h3 : Ksup P * (S.h * √S.h * S.nQ (S.Lh u)) ≤ Wc.c0 / 8 * l := by
      have := mul_le_mul_of_nonneg_right hS.h2 hl0
      rw [hl] at this ⊢
      linarith
    -- back from `L_h` to `L`
    have h4 := S.LL2 hu
    have h5 := mul_le_mul_of_nonneg_left (S.nQ_Jh_le_cj2 u) hKL.le
    have h6 : S.h * S.nQ (S.L u) ≤ 2 * l + 2 * P.KL * S.cj2 u := by linarith
    have hθ : cst P * (16 * (P.KL + 1)) = 1 := by unfold cst; field_simp
    have hcst := cst_pos P
    have h7 : cst P * (S.h * S.nQ (S.L u)) ≤ 1 / 8 * l + 1 / 8 * S.cj2 u := by
      have a1 := mul_le_mul_of_nonneg_left h6 hcst.le
      have a2 : cst P * (2 * l + 2 * P.KL * S.cj2 u)
          ≤ cst P * (16 * (P.KL + 1)) * (1 / 8 * l + 1 / 8 * S.cj2 u) := by
        have : 0 ≤ cst P * (2 * P.KL * l + 2 * l + 2 * S.cj2 u) := by positivity
        nlinarith
      rw [hθ] at a2
      linarith
    have h8 : cst P * S.cj2 u ≤ 1 / 8 * S.cj2 u := by
      have : cst P ≤ 1 / 8 := by
        unfold cst
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact mul_le_mul_of_nonneg_right this hcj
    have h9 := mul_le_mul_of_nonneg_left (add_le_add h7 h8) hc0.le
    have e1 : Ksup P * (1 / 4 * Wc.c0 * S.cj2 u - S.h * √S.h * S.nQ (S.Lh u))
        = (1 / 4 + P.KB) * Wc.c0 * S.cj2 u - Ksup P * (S.h * √S.h * S.nQ (S.Lh u)) := by
      unfold Ksup; ring
    rw [e1] at h1
    rw [S.tnj2_eq]
    have p1 : 0 ≤ Wc.c0 * l := by positivity
    have p2 : 0 ≤ Wc.c0 * S.cj2 u := by positivity
    nlinarith

include Ew in
/-- **Inf-sup stability, `thm:infsup`, `eq:infsup`**: for `U ∈ W_h` with `|||U|||_j ≠ 0`
there is `Ṽ(U) ∈ W_h`, `Ṽ(U) ≠ 0`, with
`(B_h + J)(U, Ṽ(U)) ≥ c e^{-αT} |||U|||_j |||Ṽ(U)|||_j`, `c = c' / M`.
(`|||·|||_j` is a norm on `W_h`, cf. `hdef` in `unique_solvability`, so `|||U|||_j ≠ 0`
is the condition `U ≠ 0` of the paper.) -/
theorem inf_sup_product (hS : Small S Wc) {u : X} (hu : u ∈ S.Wh) (hpos : 0 < S.tnj2 u) :
    ∃ v ∈ S.Wh, v ≠ 0 ∧
      cst P / √(Msq P Wc) * Wc.c0 * (√(S.tnj2 u) * √(S.tnj2 v)) ≤ S.BJ u v := by
  obtain ⟨v, hv, h1, h2⟩ := Ew.inf_sup hS hu
  have hv0 : v ≠ 0 := by
    rintro rfl
    have hz : S.BJ u 0 = 0 := by simpa using S.BJ_smul_right 0 u 0
    have hlow : 0 < cst P * Wc.c0 * S.tnj2 u := by
      have := cst_pos P; have := Wc.hc0; positivity
    rw [hz] at h2
    linarith
  refine ⟨v, hv, hv0, le_trans ?_ h2⟩
  have hM := Msq_pos P Wc
  have hsM : 0 < √(Msq P Wc) := Real.sqrt_pos.2 hM
  have hu0 := S.tnj2_nonneg u
  have hcst := cst_pos P; have hc0 := Wc.hc0
  have h3 : √(S.tnj2 v) ≤ √(Msq P Wc) * √(S.tnj2 u) := by
    rw [← Real.sqrt_mul hM.le]; exact Real.sqrt_le_sqrt h1
  have h4 : √(S.tnj2 u) * √(S.tnj2 u) = S.tnj2 u := Real.mul_self_sqrt hu0
  calc cst P / √(Msq P Wc) * Wc.c0 * (√(S.tnj2 u) * √(S.tnj2 v))
      ≤ cst P / √(Msq P Wc) * Wc.c0 * (√(S.tnj2 u) * (√(Msq P Wc) * √(S.tnj2 u))) := by
        gcongr
    _ = cst P * Wc.c0 * (√(S.tnj2 u) * √(S.tnj2 u)) := by field_simp
    _ = cst P * Wc.c0 * S.tnj2 u := by rw [h4]

include Ew in
/-- **Unique solvability of the discrete problem `eq:disc`** (last claim of `thm:infsup`).
`hdef` states that `‖·‖_{E(Q^h)}` is a norm on `W_h`. -/
theorem unique_solvability [FiniteDimensional ℝ S.Wh] (hS : Small S Wc)
    (hdef : ∀ u ∈ S.Wh, S.nE u = 0 → u = 0) (f : S.Wh →ₗ[ℝ] ℝ) :
    ∃! u : S.Wh, ∀ v : S.Wh, S.BJ (u : X) (v : X) = f v := by
  refine existsUnique_of_ker_trivial S.BJlin (fun u hu => ?_) f
  obtain ⟨v, hv, _, hB⟩ := Ew.inf_sup hS u.2
  have h0 : S.BJ (u : X) v = 0 := hu ⟨v, hv⟩
  have hc : 0 < cst P * Wc.c0 := mul_pos (cst_pos P) Wc.hc0
  have ht : S.tnj2 (u : X) ≤ 0 := by
    rw [h0] at hB
    by_contra hcon
    have := mul_pos hc (not_le.1 hcon)
    linarith
  have hcj : S.cj2 (u : X) ≤ 0 := (S.cj2_le_tnj2 _).trans ht
  have hq := S.nE_le' u.2
  have hq' : S.nE (u : X) ≤ 0 := by
    have := mul_le_mul_of_nonneg_left ((S.nQ_Jh_le_cj2 (u : X)).trans hcj) P.C_pos.le
    linarith
  exact Subtype.ext (hdef u u.2 (le_antisymm hq' (S.nE_nonneg _)))

end ExpWeight

end StWave
