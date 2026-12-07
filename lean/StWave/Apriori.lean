import StWave.Error

/-!
# `thm:apriori` and `cor:apriori`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

/-- Constant of the approximation estimate in the proof of `thm:apriori`. -/
def Kap (P : Consts) (kt : ℕ) : ℝ :=
  (4 * P.C + 4 * P.γN * P.C + 13) * P.cΔ ^ (2 * kt + 2)

theorem Kap_pos (P : Consts) (kt : ℕ) : 0 < Kap P kt := by
  have := P.C_pos; have := P.hγN; have := P.cΔ_pos; unfold Kap; positivity

namespace ErrorData

variable {S : Setting P X Bs Ts} (D : ErrorData S)

/-- the interpolation error `η = U^e - Π^k U^e` -/
def η : X := D.ue - D.Ih

/-- `k_min = min(k_s, k_t)` -/
def kmin : ℕ := min D.ks D.kt

/-- Scalar bookkeeping for the proof of `thm:apriori`: with `h ≃ Δt` and `h ≤ 1` all
interpolation rates are bounded by `h^{2 k_min + 1}`. -/
theorem rates :
    S.h * (S.τ ^ (2 * D.kt) + S.h ^ (2 * D.ks + 2))
        ≤ 2 * P.cΔ ^ (2 * D.kt + 2) * (S.h * S.h ^ (2 * D.kmin))
    ∧ S.h * (S.τ ^ (2 * D.kt + 2) + S.h ^ (2 * D.ks))
        ≤ 2 * P.cΔ ^ (2 * D.kt + 2) * (S.h * S.h ^ (2 * D.kmin))
    ∧ S.h⁻¹ * (S.τ ^ (2 * D.kt + 2) + S.h ^ (2 * D.ks + 2))
        ≤ 2 * P.cΔ ^ (2 * D.kt + 2) * (S.h * S.h ^ (2 * D.kmin))
    ∧ S.τ ^ (2 * D.kt + 1) + S.τ⁻¹ * S.h ^ (2 * D.ks + 2)
        ≤ 2 * P.cΔ ^ (2 * D.kt + 2) * (S.h * S.h ^ (2 * D.kmin))
    ∧ S.h ^ (2 * D.ks + 1) ≤ P.cΔ ^ (2 * D.kt + 2) * (S.h * S.h ^ (2 * D.kmin)) := by
  have hh := S.h_pos; have hh1 := S.h_le_one; have hτ := S.τ_pos; have hhi := S.hinv_pos
  have hc := P.hcΔ; have hc0 := P.cΔ_pos
  set a := S.h ^ (2 * D.kmin) with ha
  set Dc := P.cΔ ^ (2 * D.kt + 2) with hDc
  have ha0 : 0 ≤ a := pow_nonneg hh.le _
  have hD1 : 1 ≤ Dc := one_le_pow₀ hc
  have hD0 : 0 < Dc := by positivity
  have hks : 2 * D.kmin ≤ 2 * D.ks := Nat.mul_le_mul_left 2 (Nat.min_le_left _ _)
  have hkt : 2 * D.kmin ≤ 2 * D.kt := Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)
  have g0 : S.h ^ (2 * D.ks) ≤ a := pow_le_pow_of_le_one hh.le hh1 hks
  have gt : S.h ^ (2 * D.kt) ≤ a := pow_le_pow_of_le_one hh.le hh1 hkt
  have hτh : ∀ n : ℕ, S.τ ^ n ≤ P.cΔ ^ n * S.h ^ n := fun n => by
    rw [← mul_pow]; exact pow_le_pow_left₀ hτ.le S.τ_le_h n
  have hcD : ∀ n : ℕ, n ≤ 2 * D.kt + 2 → P.cΔ ^ n ≤ Dc := fun n hn =>
    pow_le_pow_right₀ hc hn
  have hh2 : S.h ^ 2 ≤ 1 := S.h_sq_le_one
  -- `Δt^{2k_t + i} ≤ D a h^i`
  have f0 : S.τ ^ (2 * D.kt) ≤ Dc * a :=
    (hτh _).trans (mul_le_mul (hcD _ (by omega)) gt (pow_nonneg hh.le _) hD0.le)
  have f1 : S.τ ^ (2 * D.kt + 1) ≤ Dc * a * S.h := by
    have h1 := hτh (2 * D.kt + 1)
    have h2 : P.cΔ ^ (2 * D.kt + 1) * S.h ^ (2 * D.kt + 1) ≤ Dc * (a * S.h) := by
      rw [pow_succ S.h]
      exact mul_le_mul (hcD _ (by omega)) (mul_le_mul_of_nonneg_right gt hh.le)
        (by positivity) hD0.le
    linarith
  have f2 : S.τ ^ (2 * D.kt + 2) ≤ Dc * a * S.h ^ 2 := by
    have h1 := hτh (2 * D.kt + 2)
    have h2 : P.cΔ ^ (2 * D.kt + 2) * S.h ^ (2 * D.kt + 2) ≤ Dc * (a * S.h ^ 2) := by
      rw [pow_add S.h]
      exact mul_le_mul le_rfl (mul_le_mul_of_nonneg_right gt (sq_nonneg _))
        (by positivity) hD0.le
    linarith
  have g1 : S.h ^ (2 * D.ks + 1) ≤ a * S.h := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right g0 hh.le
  have g2 : S.h ^ (2 * D.ks + 2) ≤ a * S.h ^ 2 := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_right g0 (sq_nonneg _)
  have ah2 : a * S.h ^ 2 ≤ a := mul_le_of_le_one_right ha0 hh2
  have aD : a ≤ Dc * a := le_mul_of_one_le_left ha0 hD1
  have Dah2 : Dc * a * S.h ^ 2 ≤ Dc * a := mul_le_of_le_one_right (by positivity) hh2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left
      (add_le_add f0 (g2.trans (ah2.trans aD))) hh.le
    linarith
  · have := mul_le_mul_of_nonneg_left
      (add_le_add (f2.trans Dah2) (g0.trans aD)) hh.le
    linarith
  · have h1 : a * S.h ^ 2 ≤ Dc * a * S.h ^ 2 :=
      mul_le_mul_of_nonneg_right aD (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add f2 (g2.trans h1)) hhi.le
    have e : S.h⁻¹ * (Dc * a * S.h ^ 2 + Dc * a * S.h ^ 2) = 2 * Dc * (S.h * a) := by
      field_simp; ring
    linarith
  · have h1 : S.τ⁻¹ * S.h ^ (2 * D.ks + 2) ≤ P.cΔ * S.h⁻¹ * (a * S.h ^ 2) :=
      mul_le_mul S.τinv_le g2 (pow_nonneg hh.le _) (by positivity)
    have e : P.cΔ * S.h⁻¹ * (a * S.h ^ 2) = P.cΔ * (a * S.h) := by field_simp
    have h2 : P.cΔ * (a * S.h) ≤ Dc * (a * S.h) := by
      have := hcD 1 (by omega)
      rw [pow_one] at this
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  · have h1 : a * S.h ≤ Dc * (a * S.h) := le_mul_of_one_le_left (by positivity) hD1
    linarith

/-- The approximation estimate in the proof of `thm:apriori`:
`|||η|||_*² + ‖Π^k U^e‖_J² ≲ h^{2 k_min + 1} ‖U^e‖²_{H^r}`. -/
theorem approx :
    S.tnstar2 D.η + S.Jh D.Ih
      ≤ Kap P D.kt * (D.Ci * D.Usq * (S.h * S.h ^ (2 * D.kmin))) := by
  have hh := S.h_pos; have hhi := S.hinv_pos; have hC := P.C_pos; have hγ := P.hγN
  have hCi := D.hCi; have hU := D.hUsq
  obtain ⟨b1, b2, b3, b4, b5⟩ := D.rates
  set Xr := S.h * S.h ^ (2 * D.kmin) with hXr
  set Dc := P.cΔ ^ (2 * D.kt + 2) with hDc
  have hCU : 0 ≤ D.Ci * D.Usq := mul_nonneg hCi hU
  -- the five building blocks, each `≤ 2 D C_i ‖U‖² h^{2k+1}`
  have t1 : S.h * S.nE (S.dt D.η) ≤ 2 * Dc * (D.Ci * D.Usq * Xr) := by
    have a1 := mul_le_mul_of_nonneg_left D.i_dt hh.le
    have a2 := mul_le_mul_of_nonneg_left b1 hCU
    unfold η; linarith
  have t2 : S.h * S.gE D.η ≤ 2 * Dc * (D.Ci * D.Usq * Xr) := by
    have a1 := mul_le_mul_of_nonneg_left D.i_grad hh.le
    have a2 := mul_le_mul_of_nonneg_left b2 hCU
    unfold η; linarith
  have t3 : S.h⁻¹ * S.nE D.η ≤ 2 * Dc * (D.Ci * D.Usq * Xr) := by
    have a1 := mul_le_mul_of_nonneg_left D.i_L2 hhi.le
    have a2 := mul_le_mul_of_nonneg_left b3 hCU
    unfold η; linarith
  have t4 : ∑ n ∈ range S.N, (S.Om n (S.bot n D.η) (S.bot n D.η)
      + S.Om (n + 1) (S.top n D.η) (S.top n D.η)) ≤ 2 * Dc * (D.Ci * D.Usq * Xr) := by
    have a1 := D.i_time
    have a2 := mul_le_mul_of_nonneg_left b4 hCU
    unfold η; linarith
  have t5 : S.Jh D.Ih ≤ Dc * (D.Ci * D.Usq * Xr) := by
    have a1 := D.i_J
    have a2 := mul_le_mul_of_nonneg_left b5 hCU
    linarith
  -- the terms of `|||η|||_*²`
  have hE := S.nE_nonneg D.η
  have r1 : S.h * S.nQ (S.L D.η) ≤ P.C * (S.h * S.nE (S.dt D.η) + S.h * S.gE D.η) := by
    have : S.nQ (S.L D.η) ≤ P.C * (S.nE (S.dt D.η) + S.gE D.η) := by
      unfold Setting.nQ Setting.nE Setting.gE
      rw [← sum_add_distrib, mul_sum]
      exact sum_le_sum fun n _ => S.L_le n D.η
    have := mul_le_mul_of_nonneg_left this hh.le
    linarith
  have r2 : S.nQ D.η ≤ S.h⁻¹ * S.nE D.η := by
    have h1 := S.nQ_le_nE D.η
    have h2 : S.nE D.η ≤ S.h⁻¹ * S.nE D.η :=
      le_mul_of_one_le_left hE ((one_le_inv₀ hh).2 S.h_le_one)
    linarith
  have r3 := S.jn2_TT_le_traces D.η
  have r4 : P.γN * S.nΓ D.η ≤ P.γN * (P.C * (S.h⁻¹ * S.nE D.η + S.h * S.gE D.η)) :=
    mul_le_mul_of_nonneg_left ((S.nΓ_le_nbd D.η).trans (S.nbd_le_cont D.η)) hγ.le
  have m1 := mul_le_mul_of_nonneg_left (add_le_add t1 t2) hC.le
  have m2 := mul_le_mul_of_nonneg_left (add_le_add t3 t2) (by positivity : 0 ≤ P.γN * P.C)
  have ht : S.tnstar2 D.η = S.h * S.nQ (S.L D.η) + S.nQ D.η + S.jn2 D.η + P.γN * S.nΓ D.η
      + S.h⁻¹ * S.nE D.η + S.h * S.gE D.η + S.TT D.η := rfl
  rw [ht]
  unfold Kap
  rw [← hDc]
  linarith

end ErrorData

namespace ExpWeight

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Ew : ExpWeight S Wc)

include Ew in
/-- **`thm:apriori`**, `eq:apriori` (squared):
`|||U^e - U_h|||² ≲ e^{2αT} (h^{2 min(k_s,k_t) + 1} ‖U‖²_{H^r} + (h⁻¹ + γ_N) C_D² h^{2m})`. -/
theorem apriori (hS : Small S Wc) (D : ErrorData S) :
    S.tn2 (D.ue - D.uh)
      ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 * (Kap P D.kt * (D.Ci * D.Usq * (S.h * S.h ^ (2 * D.kmin)))
          + (S.h⁻¹ + P.γN) * (D.CD ^ 2 * S.h ^ (2 * D.m))) := by
  have h1 := Ew.strang hS D D.Ih_mem
  have h2 := D.approx
  have h3 := mul_le_mul_of_nonneg_left D.datum
    (by have := S.hinv_pos; have := P.hγN; positivity : 0 ≤ S.h⁻¹ + P.γN)
  have hK : 0 ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 := by
    have := Kst_pos S Wc; positivity
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  unfold ErrorData.η at h2
  linarith

include Ew in
/-- **`thm:apriori`** in the form of the paper (squared): the datum term is
`(1 + γ_N) C_D² h^{2m-1}`, written as `h⁻¹ h^{2m}`. -/
theorem apriori' (hS : Small S Wc) (D : ErrorData S) :
    S.tn2 (D.ue - D.uh)
      ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 * (Kap P D.kt * (D.Ci * D.Usq * (S.h * S.h ^ (2 * D.kmin)))
          + (1 + P.γN) * (D.CD ^ 2 * (S.h⁻¹ * S.h ^ (2 * D.m)))) := by
  have h1 := Ew.apriori hS D
  have hh := S.h_pos; have hhi := S.hinv_pos; have hγ := P.hγN
  have hK : 0 ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 := by
    have := Kst_pos S Wc; positivity
  have h1i : 1 ≤ S.h⁻¹ := (one_le_inv₀ hh).2 S.h_le_one
  have hX : 0 ≤ D.CD ^ 2 * S.h ^ (2 * D.m) := by positivity
  have h2 : (S.h⁻¹ + P.γN) * (D.CD ^ 2 * S.h ^ (2 * D.m))
      ≤ (1 + P.γN) * (D.CD ^ 2 * (S.h⁻¹ * S.h ^ (2 * D.m))) := by
    have a1 : P.γN * (D.CD ^ 2 * S.h ^ (2 * D.m))
        ≤ P.γN * (S.h⁻¹ * (D.CD ^ 2 * S.h ^ (2 * D.m))) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hX h1i) hγ.le
    linarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK)
  linarith

include Ew in
/-- **`cor:apriori`**, first estimate (squared):
`‖U^e - U_h‖²_{Q^h} + γ_N ‖ρ^e - ρ_h‖²_∂` is bounded by the right-hand side of `thm:apriori`. -/
theorem apriori_L2 (hS : Small S Wc) (D : ErrorData S) :
    S.nQ (D.ue - D.uh) + P.γN * S.nΓ (D.ue - D.uh)
      ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 * (Kap P D.kt * (D.Ci * D.Usq * (S.h * S.h ^ (2 * D.kmin)))
          + (S.h⁻¹ + P.γN) * (D.CD ^ 2 * S.h ^ (2 * D.m))) := by
  refine le_trans ?_ (Ew.apriori hS D)
  have := S.jn2_nonneg (D.ue - D.uh)
  have := S.nQ_nonneg (S.L (D.ue - D.uh))
  have : 0 ≤ S.h * S.nQ (S.L (D.ue - D.uh)) := mul_nonneg S.h_pos.le this
  unfold Setting.tn2; linarith

include Ew in
/-- **`cor:apriori`**, second estimate (squared): the residual `‖L(U^e - U_h)‖²_{Q^h}`
is bounded by `h⁻¹` times the right-hand side of `thm:apriori`. -/
theorem apriori_residual (hS : Small S Wc) (D : ErrorData S) :
    S.nQ (S.L (D.ue - D.uh))
      ≤ S.h⁻¹ * (Kst S Wc * (Wc.c0⁻¹) ^ 2
        * (Kap P D.kt * (D.Ci * D.Usq * (S.h * S.h ^ (2 * D.kmin)))
          + (S.h⁻¹ + P.γN) * (D.CD ^ 2 * S.h ^ (2 * D.m)))) := by
  have hh := S.h_pos
  have h1 := Ew.apriori hS D
  have h2 : S.h * S.nQ (S.L (D.ue - D.uh)) ≤ S.tn2 (D.ue - D.uh) := by
    have := S.jn2_nonneg (D.ue - D.uh); have := S.nQ_nonneg (D.ue - D.uh)
    have := S.nΓ_nonneg (D.ue - D.uh); have := P.hγN
    have : 0 ≤ P.γN * S.nΓ (D.ue - D.uh) := by positivity
    unfold Setting.tn2; linarith
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) S.hinv_pos.le
  have e : S.h⁻¹ * (S.h * S.nQ (S.L (D.ue - D.uh))) = S.nQ (S.L (D.ue - D.uh)) := by
    field_simp
  rw [e] at h3
  exact h3

end ExpWeight

end StWave
