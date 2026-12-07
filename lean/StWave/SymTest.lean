import StWave.Forms

/-!
# Symmetric testing: `lem:symtest` and `lem:symtest2`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

/-- `C̃` of `lem:symtest`
(`= 2 (1 + c_Δ) C_geo C_tr (1 + ‖w‖_{W^{1,∞}})` in the paper, with `Cφ = 2`). -/
def Setting.Ct (S : Setting P X Bs Ts) (Wc : WConsts) : ℝ :=
  P.C * (1 + P.cΔ) * (1 + S.wW) * (P.Ktr * Wc.Cφ)

theorem Setting.Ct_nonneg (S : Setting P X Bs Ts) (Wc : WConsts) : 0 ≤ S.Ct Wc := by
  have := P.C_pos; have := P.cΔ_pos; have := S.wW_nonneg; have := P.Ktr_pos
  have := Wc.hCφ
  unfold Setting.Ct; positivity

namespace Weight

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Wt : Weight S Wc)

/-- multiplication by `φ = e^{-α t}` -/
def M : X →ₗ[ℝ] X := Wt.H ∘ₗ Wt.H

theorem M_apply (u : X) : Wt.M u = Wt.H (Wt.H u) := rfl

theorem lo_pos (n : ℕ) : 0 < Wt.lo n := lt_of_lt_of_le Wc.hc0 (Wt.c0_le_lo n)
theorem hi_pos (n : ℕ) : 0 < Wt.hi n := lt_of_lt_of_le (Wt.lo_pos n) (Wt.lo_le_hi n)
theorem phi_pos (n : ℕ) : 0 < Wt.phi n := lt_of_lt_of_le Wc.hc0 (Wt.c0_le_phi n)
include Wt in
theorem c0_le_one : Wc.c0 ≤ 1 := (Wt.c0_le_phi 0).trans (Wt.phi_le_one 0)
include Wt in
theorem one_le_c0inv : 1 ≤ Wc.c0⁻¹ := (one_le_inv₀ Wc.hc0).2 Wt.c0_le_one

theorem prev_M (k : ℕ) (u : X) : S.prev k (Wt.H (Wt.H u)) = Wt.phi k • S.prev k u := by
  cases k with
  | zero => simp [Setting.prev]
  | succ n => exact Wt.top_M n u

theorem tjump_M (k : ℕ) (u : X) : S.tjump k (Wt.H (Wt.H u)) = Wt.phi k • S.tjump k u := by
  simp only [Setting.tjump, LinearMap.sub_apply, Wt.bot_M, Wt.prev_M, smul_sub]

/-! ### weighted norms -/

/-- `‖e^{-αt/2} U‖²_{Q^h}` -/
def nQW (u : X) : ℝ := ∑ n ∈ range S.N, S.Q n (Wt.H u) (Wt.H u)
/-- `⟦e^{-αt/2} U⟧²` -/
def jnW (u : X) : ℝ :=
  ∑ n ∈ range S.N, Wt.phi n * S.Om n (S.tjump n u) (S.tjump n u)
    + Wt.phi S.N * S.Om S.N (S.prev S.N u) (S.prev S.N u)
/-- `‖e^{-αt/2} ρ‖²_{∂_s Q^h}` -/
def nΓW (u : X) : ℝ := ∑ n ∈ range S.N, S.Γ n (Wt.Hb (S.trρ u)) (Wt.Hb (S.trρ u))

theorem nQW_nonneg (u : X) : 0 ≤ Wt.nQW u := sum_nonneg fun n _ => (S.Q n).nonneg _
theorem nΓW_nonneg (u : X) : 0 ≤ Wt.nΓW u := sum_nonneg fun n _ => (S.Γ n).nonneg _

theorem nQW_ge (u : X) : Wc.c0 * S.nQ u ≤ Wt.nQW u := by
  unfold Setting.nQ nQW
  rw [mul_sum]
  exact sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_right (Wt.c0_le_lo n) ((S.Q n).nonneg u)).trans (Wt.Q_lo n u)

theorem nΓW_ge (u : X) : Wc.c0 * S.nΓ u ≤ Wt.nΓW u := by
  unfold Setting.nΓ nΓW
  rw [mul_sum]
  exact sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_right (Wt.c0_le_lo n) ((S.Γ n).nonneg _)).trans (Wt.Γ_lo n _)

theorem jnW_ge (u : X) : Wc.c0 * S.jn2 u ≤ Wt.jnW u := by
  unfold Setting.jn2 jnW
  rw [mul_add, mul_sum]
  exact add_le_add
    (sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (Wt.c0_le_phi n) ((S.Om n).nonneg _))
    (mul_le_mul_of_nonneg_right (Wt.c0_le_phi _) ((S.Om _).nonneg _))

/-- `J(U, e^{-αt} U) ≥ e^{-αT} J(U,U)` (Step 2 of `lem:symtest2`) -/
theorem Jb_M_ge (u : X) : Wc.c0 * S.Jh u ≤ S.Jb u (Wt.M u) := by
  unfold Setting.Jh Setting.Jb
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [M_apply, ← Wt.j_symm]
  exact (mul_le_mul_of_nonneg_right (Wt.c0_le_lo n) ((S.j n).nonneg u)).trans (Wt.j_lo n u)

/-! ### `lem:symtest` -/

/-- Slab-wise identity behind `lem:symtest`: `B_h + B_mc + (B_h - B_mc)` tested with
`V = e^{-αt} U`. -/
theorem slab_symm (n : ℕ) (u : X) :
    2 * (S.Q n (S.L u) (Wt.M u) + S.Om n (S.tjump n u) (S.bot n (Wt.M u))
        + (-S.Γ n (S.trρ u) (S.trn (Wt.M u)) + P.γN * S.Γ n (S.trρ u) (S.trρ (Wt.M u))))
      = Wc.α * S.Q n (Wt.H u) (Wt.H u) - S.Qd n (Wt.H u) (Wt.H u)
        + Wt.phi n * S.Om n (S.tjump n u) (S.tjump n u)
        + 2 * P.γN * S.Γ n (Wt.Hb (S.trρ u)) (Wt.Hb (S.trρ u))
        + S.Mβ n (Wt.H u) (Wt.H u)
        + (Wt.phi (n + 1) * S.Om (n + 1) (S.top n u) (S.top n u)
          - Wt.phi n * S.Om n (S.prev n u) (S.prev n u)) := by
  have h := S.ibp n u (Wt.M u)
  simp only [M_apply] at h ⊢
  rw [Wt.L_M, Wt.top_M, Wt.bot_M, Wt.trn_H, Wt.trn_H, Wt.trρ_H, Wt.trρ_H] at h
  rw [Wt.bot_M, Wt.trn_H, Wt.trn_H, Wt.trρ_H, Wt.trρ_H]
  have s1 : S.Q n u (Wt.H (Wt.H (S.L u))) = S.Q n (S.L u) (Wt.H (Wt.H u)) := by
    rw [← Wt.Q_symm, ← Wt.Q_symm, (S.Q n).symm]
  have s2 : S.Q n u (Wt.H (Wt.H u)) = S.Q n (Wt.H u) (Wt.H u) := by rw [← Wt.Q_symm]
  have s3 : S.Qd n u (Wt.H (Wt.H u)) = S.Qd n (Wt.H u) (Wt.H u) := by rw [← Wt.Qd_symm]
  have s4 : S.Mβ n u (Wt.H (Wt.H u)) = S.Mβ n (Wt.H u) (Wt.H u) := by rw [← Wt.Mβ_symm]
  have s5 : S.Γ n (S.trρ u) (Wt.Hb (Wt.Hb (S.trn u)))
      = S.Γ n (Wt.Hb (S.trρ u)) (Wt.Hb (S.trn u)) := by rw [← Wt.Γ_symm]
  have s6 : S.Γ n (S.trn u) (Wt.Hb (Wt.Hb (S.trρ u)))
      = S.Γ n (Wt.Hb (S.trρ u)) (Wt.Hb (S.trn u)) := by rw [← Wt.Γ_symm, (S.Γ n).symm]
  have s7 : S.Γ n (S.trρ u) (Wt.Hb (Wt.Hb (S.trρ u)))
      = S.Γ n (Wt.Hb (S.trρ u)) (Wt.Hb (S.trρ u)) := by rw [← Wt.Γ_symm]
  have s8 : S.Om n (S.prev n u) (S.bot n u) = S.Om n (S.bot n u) (S.prev n u) :=
    (S.Om n).symm _ _
  simp only [Setting.tjump, LinearMap.sub_apply, map_sub, map_smul, smul_eq_mul] at h ⊢
  linear_combination h - s1 + Wc.α * s2 - s3 + s6 - s5 + s4 + 2 * P.γN * s7 - Wt.phi n * s8

/-- The identity of `lem:symtest`:
`2 B_h(U, e^{-αt}U) = ((α - div w) e^{-αt}U, U) + ⟦e^{-αt/2}U⟧² + 2γ_N ‖e^{-αt/2}ρ‖²
  + (B_h - B_mc)(U, e^{-αt}U)`. -/
theorem symm_id (u : X) :
    2 * S.Bh u (Wt.M u)
      = Wc.α * Wt.nQW u - ∑ n ∈ range S.N, S.Qd n (Wt.H u) (Wt.H u) + Wt.jnW u
        + 2 * P.γN * Wt.nΓW u + ∑ n ∈ range S.N, S.Mβ n (Wt.H u) (Wt.H u) := by
  unfold Setting.Bh Setting.Nb nQW jnW nΓW
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, sum_congr rfl (fun n _ => Wt.slab_symm n u)]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib]
  have ht := sum_range_sub (fun k => Wt.phi k * S.Om k (S.prev k u) (S.prev k u)) S.N
  have h0 : S.prev 0 u = 0 := rfl
  have hs : ∀ n, S.prev (n + 1) u = S.top n u := fun n => rfl
  simp only [h0, hs, map_zero, mul_zero, sub_zero] at ht
  rw [ht, ← mul_sum, ← mul_sum]
  ring

omit Wt in
/-- `|(div w V, V)| ≤ |div w|_∞ ‖V‖²` -/
theorem _root_.StWave.Setting.Qd_diag_le (S : Setting P X Bs Ts) (n : ℕ) (v : X) :
    S.Qd n v v ≤ S.divInf * S.Q n v v := by
  have h := (le_abs_self _).trans (S.Qd_le n v v)
  rwa [mul_assoc, Real.mul_self_sqrt ((S.Q n).nonneg v)] at h

/-- The geometric mismatch on slab `n` for `V = e^{-αt} U`
(last part of the proof of `lem:symtest`). -/
theorem mismatch_slab (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    |S.Mβ n (Wt.H u) (Wt.H u)|
      ≤ S.Ct Wc * (S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u) := by
  have hC := P.C_pos; have hh := S.h_pos; have hhi := S.hinv_pos; have hτ := S.τ_pos
  have hw := S.wW_nonneg; have hK1 := P.K1_pos; have hCφ := Wc.hCφ
  have hlo := Wt.lo_pos n; have hhi' := Wt.hi_pos n
  have hj := (S.j n).nonneg u; have hQ := (S.Q n).nonneg u
  have hQH := (S.Q n).nonneg (Wt.H u)
  set b := S.bd n (Wt.H u) (Wt.H u) with hb
  have hb0 : 0 ≤ b := (S.bd n).nonneg _
  have h1 : |S.Mβ n (Wt.H u) (Wt.H u)| ≤ P.C * (S.h + S.τ) * (1 + S.wW) * b := by
    have := S.mis_le n (Wt.H u) (Wt.H u)
    rwa [mul_assoc (P.C * (S.h + S.τ) * (1 + S.wW)), Real.mul_self_sqrt hb0] at this
  -- `‖e^{-αt/2}U‖²_∂ ≤ C_tr h⁻¹ Cφ (‖e^{-αt/2}U‖²_Q + h j(U,U))`
  have h2 : b ≤ P.Ktr * Wc.Cφ * S.h⁻¹ * (S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u) := by
    have a1 := S.trace_poly n (Wt.H_mem u hu)
    have a2 := Wt.E_hi n u
    have a3 := S.gp1 n u hu
    have a4 : Wt.hi n * S.Q n u u ≤ Wc.Cφ * S.Q n (Wt.H u) (Wt.H u) := by
      calc Wt.hi n * S.Q n u u ≤ Wc.Cφ * Wt.lo n * S.Q n u u :=
            mul_le_mul_of_nonneg_right (Wt.hi_le n) hQ
        _ = Wc.Cφ * (Wt.lo n * S.Q n u u) := by ring
        _ ≤ Wc.Cφ * S.Q n (Wt.H u) (Wt.H u) :=
            mul_le_mul_of_nonneg_left (Wt.Q_lo n u) (by linarith)
    have a5 : Wt.hi n * (S.h * S.j n u u) ≤ Wc.Cφ * (S.h * S.j n u u) := by
      have : 0 ≤ S.h * S.j n u u := by positivity
      exact mul_le_mul_of_nonneg_right ((Wt.hi_le_one n).trans hCφ) this
    have a6 : S.E n (Wt.H u) (Wt.H u)
        ≤ P.C * Wc.Cφ * (S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u) := by
      have := mul_le_mul_of_nonneg_left a3 hhi'.le
      have := mul_le_mul_of_nonneg_left (add_le_add a5 a4) hC.le
      nlinarith
    have a7 := mul_le_mul_of_nonneg_left a6 (by positivity : 0 ≤ P.K1 * S.h⁻¹)
    unfold Consts.Ktr
    calc b ≤ P.K1 * S.h⁻¹ * S.E n (Wt.H u) (Wt.H u) := a1
      _ ≤ P.K1 * S.h⁻¹ * (P.C * Wc.Cφ * (S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u)) := a7
      _ = P.K1 * P.C * Wc.Cφ * S.h⁻¹ * (S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u) := by ring
  have h3 : (S.h + S.τ) * S.h⁻¹ ≤ 1 + P.cΔ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hh]
    nlinarith [S.τ_le_h]
  set Y := S.Q n (Wt.H u) (Wt.H u) + S.h * S.j n u u with hY
  have hY0 : 0 ≤ Y := by positivity
  have hKtr := P.Ktr_pos
  calc |S.Mβ n (Wt.H u) (Wt.H u)| ≤ P.C * (S.h + S.τ) * (1 + S.wW) * b := h1
    _ ≤ P.C * (S.h + S.τ) * (1 + S.wW) * (P.Ktr * Wc.Cφ * S.h⁻¹ * Y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = P.C * (1 + S.wW) * (P.Ktr * Wc.Cφ) * Y * ((S.h + S.τ) * S.h⁻¹) := by ring
    _ ≤ P.C * (1 + S.wW) * (P.Ktr * Wc.Cφ) * Y * (1 + P.cΔ) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = S.Ct Wc * Y := by unfold Setting.Ct; ring

/-- **`lem:symtest`**, `eq:symtest` (multiplied by 2). -/
theorem symtest {u : X} (hu : u ∈ S.Wh) :
    (Wc.α - S.divInf - S.Ct Wc) * Wt.nQW u + Wt.jnW u + 2 * P.γN * Wt.nΓW u
        - S.Ct Wc * (S.h * S.Jh u)
      ≤ 2 * S.Bh u (Wt.M u) := by
  have hid := Wt.symm_id u
  have hd : ∑ n ∈ range S.N, S.Qd n (Wt.H u) (Wt.H u) ≤ S.divInf * Wt.nQW u := by
    unfold nQW; rw [mul_sum]
    exact sum_le_sum fun n _ => S.Qd_diag_le n _
  have hm : -(S.Ct Wc * (Wt.nQW u + S.h * S.Jh u))
      ≤ ∑ n ∈ range S.N, S.Mβ n (Wt.H u) (Wt.H u) := by
    unfold nQW Setting.Jh
    rw [mul_sum, ← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    exact sum_le_sum fun n _ => (abs_le.1 (Wt.mismatch_slab n hu)).1
  linarith

/-- `lem:symtest` in the form used in Step 1 of `lem:symtest2`, with `α` as in `lem:symtest2`. -/
theorem symtest_c0 (hα : S.divInf + S.Ct Wc + 2 ≤ Wc.α) {u : X} (hu : u ∈ S.Wh) :
    Wc.c0 * (S.nQ u + 1 / 2 * S.jn2 u + P.γN * S.nΓ u) - 1 / 2 * S.Ct Wc * (S.h * S.Jh u)
      ≤ S.Bh u (Wt.M u) := by
  have h := Wt.symtest hu
  have h1 := Wt.nQW_ge u; have h2 := Wt.jnW_ge u
  have h3 := mul_le_mul_of_nonneg_left (Wt.nΓW_ge u) P.hγN.le
  have h4 : 2 * Wt.nQW u ≤ (Wc.α - S.divInf - S.Ct Wc) * Wt.nQW u :=
    mul_le_mul_of_nonneg_right (by linarith) (Wt.nQW_nonneg u)
  linarith

end Weight

end StWave
