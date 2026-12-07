import StWave.SymTest

/-!
# `lem:symtest2`: symmetric testing with `Π_t(e^{-αt} U)`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

/-- The Nitsche term, estimated by Young's inequality with the weight `c` of the available
positive boundary term (proof of `lem:symtest2`, Step 1). -/
theorem Setting.Nb_le (S : Setting P X Bs Ts) {c : ℝ} (hc : 0 < c) (u v : X) :
    S.Nb u v ≤ 1 / 2 * c * P.γN * S.nΓ u + c⁻¹ * (P.γN⁻¹ + P.γN) * S.nbd v := by
  have hγ := P.hγN
  have hγi : 0 < P.γN⁻¹ := inv_pos.2 hγ
  have hci : 0 < c⁻¹ := inv_pos.2 hc
  unfold Setting.Nb Setting.nΓ Setting.nbd
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have y1 := (S.Γ n).young_ge (by positivity : 0 < c * P.γN / 2) (S.trρ u) (S.trn v)
  have y2 := (S.Γ n).young_le (by positivity : 0 < c / 2) (S.trρ u) (S.trρ v)
  have e1 : (c * P.γN / 2)⁻¹ = 2 * (c⁻¹ * P.γN⁻¹) := by field_simp
  have e2 : (c / 2)⁻¹ = 2 * c⁻¹ := by field_simp
  rw [e1] at y1
  rw [e2] at y2
  have y3 := mul_le_mul_of_nonneg_left y2 (by positivity : 0 ≤ P.γN / 2)
  have b1 := mul_le_mul_of_nonneg_left (S.trn_le n v) (by positivity : 0 ≤ c⁻¹ * P.γN⁻¹)
  have b2 := mul_le_mul_of_nonneg_left (S.trρ_le n v) (by positivity : 0 ≤ c⁻¹ * P.γN)
  nlinarith [y1, y3, b1, b2]

namespace ExpWeight

/-! ### constants of the remainder `V_Δ` -/

/-- `‖V_Δ‖²_E ≤ Kr1 h² ‖U‖²_E`, `eq:VDelta` -/
def Kr1 (P : Consts) (Wc : WConsts) : ℝ := Wc.Cs * P.cΔ ^ 2
/-- `‖∂_t V_Δ‖²_E ≤ Krd ‖U‖²_E`, `eq:VDelta` -/
def Krd (P : Consts) (Wc : WConsts) : ℝ := Wc.Cs * (P.C + 1)
/-- `‖∇V_Δ‖²_E ≤ Krg ‖U‖²_E`, `eq:VDelta2`, and `‖V_Δ‖²_J ≤ Krg h ‖U‖²_E` -/
def Krg (P : Consts) (Wc : WConsts) : ℝ := P.C * Kr1 P Wc
/-- `‖V_Δ‖²_∂ ≤ Krb h ‖U‖²_E`, `eq:VDelta3` -/
def Krb (P : Consts) (Wc : WConsts) : ℝ := P.K1 * Kr1 P Wc
/-- temporal traces of `V_Δ` -/
def Krt (P : Consts) (Wc : WConsts) : ℝ := P.C * (Wc.Cs + Krd P Wc) * P.cΔ
/-- `‖L V_Δ‖²_Q ≤ KrL ‖U‖²_E` -/
def KrL (P : Consts) (Wc : WConsts) : ℝ := P.C * (Krd P Wc + Krg P Wc)

theorem Cs_pos (Wc : WConsts) : 0 < Wc.Cs := lt_of_lt_of_le one_pos Wc.hCs
theorem Kr1_pos (P : Consts) (Wc : WConsts) : 0 < Kr1 P Wc := by
  have := Cs_pos Wc; have := P.cΔ_pos; unfold Kr1; positivity
theorem Krd_pos (P : Consts) (Wc : WConsts) : 0 < Krd P Wc := by
  have := Cs_pos Wc; have := P.C_pos; unfold Krd; positivity
theorem Krg_pos (P : Consts) (Wc : WConsts) : 0 < Krg P Wc := by
  have := Kr1_pos P Wc; have := P.C_pos; unfold Krg; positivity
theorem Krb_pos (P : Consts) (Wc : WConsts) : 0 < Krb P Wc := by
  have := Kr1_pos P Wc; have := P.K1_pos; unfold Krb; positivity
theorem Krt_pos (P : Consts) (Wc : WConsts) : 0 < Krt P Wc := by
  have := Cs_pos Wc; have := Krd_pos P Wc; have := P.C_pos; have := P.cΔ_pos
  unfold Krt; positivity
theorem KrL_pos (P : Consts) (Wc : WConsts) : 0 < KrL P Wc := by
  have := Krd_pos P Wc; have := Krg_pos P Wc; have := P.C_pos; unfold KrL; positivity

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Ew : ExpWeight S Wc)

/-- the remainder `V_Δ = (Id - Π_t)(e^{-αt} U)` -/
def r : X →ₗ[ℝ] X := Ew.toWeight.M - Ew.Pw

theorem r_apply (u : X) : Ew.r u = Ew.H (Ew.H u) - Ew.Pw u := rfl

theorem r_mem' {u : X} (hu : u ∈ S.Wh) : Ew.r u ∈ S.Ws := Ew.r_mem u hu

theorem Pw_eq (u : X) : Ew.Pw u = Ew.toWeight.M u - Ew.r u := by
  rw [r_apply, Weight.M_apply]; abel

/-! ### slab-wise bounds for `V_Δ`, `eq:VDelta`–`eq:VDelta3` -/

theorem r_E_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.E n (Ew.r u) (Ew.r u) ≤ Kr1 P Wc * S.h ^ 2 * S.E n u u := by
  have h1 := Ew.superapprox n u hu
  have hE := (S.E n).nonneg u
  have hCs := Cs_pos Wc
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right S.τ_sq_le hE) hCs.le
  unfold Kr1; rw [r_apply]; linarith

theorem r_dt_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.E n (S.dt (Ew.r u)) (S.dt (Ew.r u)) ≤ Krd P Wc * S.E n u u := by
  have h1 := Ew.superapprox_dt n u hu
  have h2 := S.inv_time n u hu
  have hE := (S.E n).nonneg u
  have hCs := Cs_pos Wc
  have hτ2 : S.τ ^ 2 ≤ 1 := pow_le_one₀ S.τ_pos.le S.τ_le_one
  have h3 : S.τ ^ 2 * S.E n u u ≤ S.E n u u := mul_le_of_le_one_left hE hτ2
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hCs.le
  unfold Krd; rw [r_apply]; linarith

theorem r_Eg_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.Eg n (Ew.r u) (Ew.r u) ≤ Krg P Wc * S.E n u u := by
  have hh := S.h_pos
  have a1 := S.inv_space n _ (Ew.r_mem' hu)
  have a2 := mul_le_mul_of_nonneg_left (Ew.r_E_le n hu) P.C_pos.le
  have a3 : S.h ^ 2 * S.Eg n (Ew.r u) (Ew.r u) ≤ S.h ^ 2 * (Krg P Wc * S.E n u u) := by
    unfold Krg; linarith
  exact le_of_mul_le_mul_left a3 (by positivity)

theorem r_bd_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.bd n (Ew.r u) (Ew.r u) ≤ Krb P Wc * (S.h * S.E n u u) := by
  have hh := S.h_pos; have hhi := S.hinv_pos; have hK1 := P.K1_pos
  have a1 := S.trace_poly n (Ew.r_mem' hu)
  have a2 := mul_le_mul_of_nonneg_left (Ew.r_E_le n hu) (by positivity : 0 ≤ P.K1 * S.h⁻¹)
  have e : P.K1 * S.h⁻¹ * (Kr1 P Wc * S.h ^ 2 * S.E n u u)
      = P.K1 * Kr1 P Wc * (S.h * S.E n u u) := by field_simp
  unfold Krb; linarith

theorem r_tr_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.Om n (S.bot n (Ew.r u)) (S.bot n (Ew.r u))
        + S.Om (n + 1) (S.top n (Ew.r u)) (S.top n (Ew.r u))
      ≤ Krt P Wc * (S.h * S.E n u u) := by
  have hτ := S.τ_pos; have hτi := S.τinv_pos; have hC := P.C_pos
  have hE := (S.E n).nonneg u
  have hCs := Cs_pos Wc; have hKrd := Krd_pos P Wc
  have a1 := S.trace_time n (Ew.r u)
  have a2 := mul_le_mul_of_nonneg_left (Ew.superapprox n u hu) hτi.le
  rw [← r_apply] at a2
  have e : S.τ⁻¹ * (Wc.Cs * S.τ ^ 2 * S.E n u u) = Wc.Cs * (S.τ * S.E n u u) := by
    field_simp
  rw [e] at a2
  have a3 := mul_le_mul_of_nonneg_left (Ew.r_dt_le n hu) hτ.le
  have a4 : S.τ⁻¹ * S.E n (Ew.r u) (Ew.r u) + S.τ * S.E n (S.dt (Ew.r u)) (S.dt (Ew.r u))
      ≤ (Wc.Cs + Krd P Wc) * (S.τ * S.E n u u) := by linarith
  have a5 : S.τ * S.E n u u ≤ P.cΔ * (S.h * S.E n u u) := by
    have := mul_le_mul_of_nonneg_right S.τ_le_h hE
    linarith
  have a6 := mul_le_mul_of_nonneg_left a4 hC.le
  have a7 := mul_le_mul_of_nonneg_left a5 (by positivity : 0 ≤ P.C * (Wc.Cs + Krd P Wc))
  unfold Krt; linarith

theorem r_j_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.j n (Ew.r u) (Ew.r u) ≤ Krg P Wc * (S.h * S.E n u u) := by
  have hh := S.h_pos; have hhi := S.hinv_pos; have hC := P.C_pos
  have a1 := S.patch n _ (Ew.r_mem' hu)
  have a2 := mul_le_mul_of_nonneg_left (Ew.r_E_le n hu) (by positivity : 0 ≤ P.C * S.h⁻¹)
  have e : P.C * S.h⁻¹ * (Kr1 P Wc * S.h ^ 2 * S.E n u u)
      = P.C * Kr1 P Wc * (S.h * S.E n u u) := by field_simp
  unfold Krg; linarith

theorem r_L_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.Q n (S.L (Ew.r u)) (S.L (Ew.r u)) ≤ KrL P Wc * S.E n u u := by
  have a1 := S.L_le n (Ew.r u)
  have a2 := mul_le_mul_of_nonneg_left
    (add_le_add (Ew.r_dt_le n hu) (Ew.r_Eg_le n hu)) P.C_pos.le
  unfold KrL; linarith

/-! ### global bounds for `V_Δ` -/

theorem nE_r_le {u : X} (hu : u ∈ S.Wh) : S.nE (Ew.r u) ≤ Kr1 P Wc * S.h ^ 2 * S.nE u := by
  unfold Setting.nE; rw [mul_sum]
  exact sum_le_sum fun n _ => Ew.r_E_le n hu

theorem nbd_r_le {u : X} (hu : u ∈ S.Wh) : S.nbd (Ew.r u) ≤ Krb P Wc * (S.h * S.nE u) := by
  unfold Setting.nbd Setting.nE; rw [mul_sum, mul_sum]
  exact sum_le_sum fun n _ => Ew.r_bd_le n hu

theorem tr_r_le {u : X} (hu : u ∈ S.Wh) :
    ∑ n ∈ range S.N, (S.Om n (S.bot n (Ew.r u)) (S.bot n (Ew.r u))
        + S.Om (n + 1) (S.top n (Ew.r u)) (S.top n (Ew.r u)))
      ≤ Krt P Wc * (S.h * S.nE u) := by
  unfold Setting.nE; rw [mul_sum, mul_sum]
  exact sum_le_sum fun n _ => Ew.r_tr_le n hu

theorem Jh_r_le {u : X} (hu : u ∈ S.Wh) : S.Jh (Ew.r u) ≤ Krg P Wc * (S.h * S.nE u) := by
  unfold Setting.Jh Setting.nE; rw [mul_sum, mul_sum]
  exact sum_le_sum fun n _ => Ew.r_j_le n hu

theorem nQL_r_le {u : X} (hu : u ∈ S.Wh) : S.nQ (S.L (Ew.r u)) ≤ KrL P Wc * S.nE u := by
  unfold Setting.nQ Setting.nE; rw [mul_sum]
  exact sum_le_sum fun n _ => Ew.r_L_le n hu

/-! ### Step 1 of `lem:symtest2`: the three groups of terms of `B_h(U, V_Δ)` -/

/-- the volume term -/
theorem vol_r {u : X} (hu : u ∈ S.Wh) :
    ∑ n ∈ range S.N, S.Q n (S.L u) (Ew.r u)
      ≤ S.h * √S.h * S.nQ (S.Lh u) + P.KL * √S.h * (S.nQ u + S.Jh u)
        + 1 / 2 * Kr1 P Wc * √S.h * S.nE u := by
  have hh := S.h_pos
  have hs0 : 0 < √S.h := Real.sqrt_pos.2 hh
  have hss : √S.h * √S.h = S.h := Real.mul_self_sqrt hh.le
  have ht : 0 < S.h * √S.h := by positivity
  have Y : 2 * ∑ n ∈ range S.N, S.Q n (S.L u) (Ew.r u)
      ≤ S.h * √S.h * S.nQ (S.L u) + (S.h * √S.h)⁻¹ * S.nQ (Ew.r u) :=
    SemiIP.sum_young_le (range S.N) S.Q (fun _ => S.L u) (fun _ => Ew.r u) ht
  have e : S.L u = S.Lh u + (S.L u - S.Lh u) := by abel
  have a1 := S.nQ_add_le (S.Lh u) (S.L u - S.Lh u)
  rw [← e] at a1
  have a2 := S.nQ_le_nE (S.L u - S.Lh u)
  have a3 := S.LLh hu
  have c1 : S.h * S.nQ (S.L u)
      ≤ 2 * (S.h * S.nQ (S.Lh u)) + 2 * (P.KL * (S.nQ u + S.Jh u)) := by
    have := mul_le_mul_of_nonneg_left a1 hh.le
    have := mul_le_mul_of_nonneg_left a2 hh.le
    linarith
  have b1 := mul_le_mul_of_nonneg_left c1 hs0.le
  have b2 : (S.h * √S.h)⁻¹ * S.nQ (Ew.r u) ≤ Kr1 P Wc * √S.h * S.nE u := by
    have d1 := (S.nQ_le_nE (Ew.r u)).trans (Ew.nE_r_le hu)
    have d2 := mul_le_mul_of_nonneg_left d1 (inv_pos.2 ht).le
    have e2 : (S.h * √S.h)⁻¹ * (Kr1 P Wc * S.h ^ 2 * S.nE u) = Kr1 P Wc * √S.h * S.nE u := by
      have e3 : S.h ^ 2 = (S.h * √S.h) * √S.h := by nlinarith
      rw [e3]; field_simp
    linarith
  linarith

/-- the jump terms -/
theorem jump_r {u : X} (hu : u ∈ S.Wh) :
    ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.bot n (Ew.r u))
      ≤ 1 / 2 * √S.h * S.jn2 u + 1 / 2 * Krt P Wc * √S.h * S.nE u := by
  have hh := S.h_pos
  have hs0 : 0 < √S.h := Real.sqrt_pos.2 hh
  have hss : √S.h * √S.h = S.h := Real.mul_self_sqrt hh.le
  have Y := SemiIP.sum_young_le (range S.N) S.Om (fun n => S.tjump n u)
    (fun n => S.bot n (Ew.r u)) hs0
  beta_reduce at Y
  have a1 : ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.tjump n u) ≤ S.jn2 u := by
    have := (S.Om S.N).nonneg (S.prev S.N u)
    unfold Setting.jn2; linarith
  have a2 : ∑ n ∈ range S.N, S.Om n (S.bot n (Ew.r u)) (S.bot n (Ew.r u))
      ≤ Krt P Wc * (S.h * S.nE u) :=
    (sum_le_sum fun n _ => by
      have := (S.Om (n + 1)).nonneg (S.top n (Ew.r u)); linarith).trans (Ew.tr_r_le hu)
  have b1 := mul_le_mul_of_nonneg_left a1 hs0.le
  have b2 := mul_le_mul_of_nonneg_left a2 (inv_pos.2 hs0).le
  have e2 : (√S.h)⁻¹ * (Krt P Wc * (S.h * S.nE u)) = Krt P Wc * √S.h * S.nE u := by
    have e3 : S.h * S.nE u = √S.h * (√S.h * S.nE u) := by rw [← mul_assoc, hss]
    rw [e3]; field_simp
  rw [e2] at b2
  linarith

/-! ### `lem:symtest2` -/

/-- the constant `C_a` (coefficient of `√h`) in the proof of `lem:symtest2` -/
noncomputable def Ka (P : Consts) (Wc : WConsts) : ℝ :=
  P.KL + 1 / 2 * (Kr1 P Wc + Krt P Wc) * P.C + 1 / 2
/-- the constant `B` (coefficient of `e^{αT} h`) in the proof of `lem:symtest2` -/
noncomputable def Kb (S : Setting P X Bs Ts) (Wc : WConsts) : ℝ :=
  (P.γN⁻¹ + P.γN) * Krb P Wc * P.C + Krg P Wc * P.C + 1 / 2 * S.Ct Wc

theorem Ka_pos (P : Consts) (Wc : WConsts) : 0 < Ka P Wc := by
  have := P.KL_pos; have := Kr1_pos P Wc; have := Krt_pos P Wc; have := P.C_pos
  unfold Ka; positivity
theorem Kb_pos (S : Setting P X Bs Ts) (Wc : WConsts) : 0 < Kb S Wc := by
  have := P.hγN; have := Krb_pos P Wc; have := Krg_pos P Wc; have := P.C_pos
  have := S.Ct_nonneg Wc
  have : 0 < P.γN⁻¹ := inv_pos.2 P.hγN
  unfold Kb; positivity

/-- **`lem:symtest2`**, `eq:symtest2`. The smallness condition `h ≤ h_0` of the paper is the
hypothesis `hsmall`: `C_a √h + e^{αT} B h ≤ e^{-αT}/4` (Step 3 of the proof). -/
theorem symtest2 (hα : S.divInf + S.Ct Wc + 2 ≤ Wc.α)
    (hsmall : Ka P Wc * √S.h + Kb S Wc * Wc.c0⁻¹ * S.h ≤ Wc.c0 / 4)
    {u : X} (hu : u ∈ S.Wh) :
    1 / 4 * Wc.c0 * S.cj2 u - S.h * √S.h * S.nQ (S.Lh u) ≤ S.BJ u (Ew.Pw u) := by
  have hh := S.h_pos
  have hs0 : 0 < √S.h := Real.sqrt_pos.2 hh
  have hc0 := Wc.hc0
  have hi1 := Ew.toWeight.one_le_c0inv
  have hi0 : 0 < Wc.c0⁻¹ := inv_pos.2 hc0
  have hγ := P.hγN
  have hγi : 0 < P.γN⁻¹ := inv_pos.2 hγ
  have hC := P.C_pos; have hKL := P.KL_pos
  have hKr1 := Kr1_pos P Wc; have hKrt := Krt_pos P Wc; have hKrb := Krb_pos P Wc
  have hKrg := Krg_pos P Wc; have hCt := S.Ct_nonneg Wc
  -- the pieces
  have hA := Ew.toWeight.symtest_c0 hα hu
  have hV := Ew.vol_r hu
  have hJp := Ew.jump_r hu
  have hN := S.Nb_le hc0 u (Ew.r u)
  have hbd := mul_le_mul_of_nonneg_left (Ew.nbd_r_le hu)
    (by positivity : 0 ≤ Wc.c0⁻¹ * (P.γN⁻¹ + P.γN))
  have hCJ := Ew.toWeight.Jb_M_ge u
  have hD : S.Jb u (Ew.r u) ≤ 1 / 4 * Wc.c0 * S.Jh u + Wc.c0⁻¹ * S.Jh (Ew.r u) := by
    have Y : 2 * S.Jb u (Ew.r u) ≤ Wc.c0 / 2 * S.Jh u + (Wc.c0 / 2)⁻¹ * S.Jh (Ew.r u) :=
      SemiIP.sum_young_le (range S.N) S.j (fun _ => u) (fun _ => Ew.r u)
        (by positivity : 0 < Wc.c0 / 2)
    have e2 : (Wc.c0 / 2)⁻¹ = 2 * Wc.c0⁻¹ := by field_simp
    rw [e2] at Y
    linarith
  have hJr := mul_le_mul_of_nonneg_left (Ew.Jh_r_le hu) hi0.le
  have eB : S.BJ u (Ew.Pw u)
      = S.Bh u (Ew.toWeight.M u) - S.Bh u (Ew.r u)
        + (S.Jb u (Ew.toWeight.M u) - S.Jb u (Ew.r u)) := by
    rw [Ew.Pw_eq]; unfold Setting.BJ; rw [S.Bh_sub_right, S.Jb_sub_right]
  have eBr : S.Bh u (Ew.r u)
      = ∑ n ∈ range S.N, S.Q n (S.L u) (Ew.r u)
        + ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.bot n (Ew.r u)) + S.Nb u (Ew.r u) := rfl
  -- abbreviations
  have hq := S.nQ_nonneg u; have hJ := S.Jh_nonneg u; have hjn := S.jn2_nonneg u
  have hg := S.nΓ_nonneg u; have he := S.nE_nonneg u
  have he' := S.nE_le' hu
  set q := S.nQ u with hq_def
  set J := S.Jh u with hJ_def
  set jn := S.jn2 u with hjn_def
  set g := S.nΓ u with hg_def
  set e := S.nE u with he_def
  set Z := q + jn + J with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hYZ : q + J ≤ Z := by linarith
  have hjZ : jn ≤ Z := by linarith
  have hJZ : J ≤ Z := by linarith
  have heZ : e ≤ P.C * Z := he'.trans (mul_le_mul_of_nonneg_left hYZ hC.le)
  -- the negative terms
  have T1 : P.KL * √S.h * (q + J) ≤ P.KL * √S.h * Z := by gcongr
  have T2 : 1 / 2 * Kr1 P Wc * √S.h * e + 1 / 2 * Krt P Wc * √S.h * e
      ≤ 1 / 2 * (Kr1 P Wc + Krt P Wc) * √S.h * (P.C * Z) := by
    have := mul_le_mul_of_nonneg_left heZ
      (by positivity : 0 ≤ 1 / 2 * (Kr1 P Wc + Krt P Wc) * √S.h)
    linarith
  have T3 : 1 / 2 * √S.h * jn ≤ 1 / 2 * √S.h * Z := by gcongr
  have T4 : Wc.c0⁻¹ * (P.γN⁻¹ + P.γN) * (Krb P Wc * (S.h * e))
      ≤ Wc.c0⁻¹ * (P.γN⁻¹ + P.γN) * (Krb P Wc * (S.h * (P.C * Z))) := by gcongr
  have T5 : Wc.c0⁻¹ * (Krg P Wc * (S.h * e))
      ≤ Wc.c0⁻¹ * (Krg P Wc * (S.h * (P.C * Z))) := by gcongr
  have T6 : 1 / 2 * S.Ct Wc * (S.h * J) ≤ 1 / 2 * S.Ct Wc * (Wc.c0⁻¹ * (S.h * Z)) := by
    have h1 : S.h * J ≤ S.h * Z := by gcongr
    have h2 : S.h * Z ≤ Wc.c0⁻¹ * (S.h * Z) :=
      le_mul_of_one_le_left (by positivity) hi1
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  have hsum : P.KL * √S.h * Z + 1 / 2 * (Kr1 P Wc + Krt P Wc) * √S.h * (P.C * Z)
      + 1 / 2 * √S.h * Z + Wc.c0⁻¹ * (P.γN⁻¹ + P.γN) * (Krb P Wc * (S.h * (P.C * Z)))
      + Wc.c0⁻¹ * (Krg P Wc * (S.h * (P.C * Z))) + 1 / 2 * S.Ct Wc * (Wc.c0⁻¹ * (S.h * Z))
      = (Ka P Wc * √S.h + Kb S Wc * Wc.c0⁻¹ * S.h) * Z := by
    unfold Ka Kb; ring
  have hsm := mul_le_mul_of_nonneg_right hsmall hZ0
  have p1 : 0 ≤ Wc.c0 * q := by positivity
  have p2 : 0 ≤ Wc.c0 * P.γN * g := by positivity
  have p3 : 0 ≤ Wc.c0 * J := by positivity
  have hcj : S.cj2 u = jn + q + P.γN * g + J := rfl
  rw [hcj, eB, eBr]
  linarith

end ExpWeight

end StWave
