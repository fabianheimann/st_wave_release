import StWave.Setting

/-!
# Consequences of the primitive inequalities

`eq:gp2`, `eq:trace2`, the last statement of `lem:trace`, `lem:coef`,
`lem:LLh`, and the auxiliary bounds `eq:LhJ`, `eq:LhL2`, `eq:LhE` of `lem:testbound`.
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

namespace Consts

variable (P : Consts)

theorem C_pos : 0 < P.C := lt_of_lt_of_le one_pos P.hC
theorem cΔ_pos : 0 < P.cΔ := lt_of_lt_of_le one_pos P.hcΔ

/-- constant of the discrete trace inequalities (`eq:gp2` and last statement of `lem:trace`) -/
def K1 : ℝ := P.C * (1 + P.C)
/-- `C_tr` of `eq:trace2` -/
def Ktr : ℝ := P.K1 * P.C
/-- constant of `lem:coef` -/
def Kco : ℝ := P.C ^ 2 * (1 + P.C)
/-- `C_L` of `lem:LLh` -/
def KL : ℝ := 2 * P.C ^ 3 + 2 * P.C * P.Kco
/-- `C_J` of `eq:LhJ` -/
def KJ : ℝ := 4 * P.C * P.cΔ ^ 2 + (4 + 2 * P.C ^ 2) * P.Kco
/-- constant of `eq:LhE` -/
def KE : ℝ := P.C * (P.KJ + 2 * P.KL + 2)

theorem K1_pos : 0 < P.K1 := by have := P.C_pos; unfold K1; positivity
theorem Ktr_pos : 0 < P.Ktr := by have := P.C_pos; have := P.K1_pos; unfold Ktr; positivity
theorem Kco_pos : 0 < P.Kco := by have := P.C_pos; unfold Kco; positivity
theorem KL_pos : 0 < P.KL := by
  have := P.C_pos; have := P.Kco_pos; unfold KL; positivity
theorem KJ_pos : 0 < P.KJ := by
  have := P.C_pos; have := P.Kco_pos; have := P.cΔ_pos; unfold KJ; positivity
theorem KE_pos : 0 < P.KE := by
  have := P.C_pos; have := P.KJ_pos; have := P.KL_pos; unfold KE; positivity

end Consts

namespace Setting

variable (S : Setting P X Bs Ts)

/-! ### scalars -/

theorem hinv_pos : 0 < S.h⁻¹ := inv_pos.2 S.h_pos
theorem τinv_pos : 0 < S.τ⁻¹ := inv_pos.2 S.τ_pos

/-- `Δt⁻¹ ≤ c_Δ h⁻¹` -/
theorem τinv_le : S.τ⁻¹ ≤ P.cΔ * S.h⁻¹ := by
  have hh := S.h_pos; have hτ := S.τ_pos
  rw [← div_eq_mul_inv, le_div_iff₀ hh, inv_mul_le_iff₀ hτ]
  linarith [S.h_le_τ]

/-- `h² ≤ c_Δ² Δt²` -/
theorem h_sq_le : S.h ^ 2 ≤ P.cΔ ^ 2 * S.τ ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ S.h_pos.le S.h_le_τ 2

/-- `Δt² ≤ c_Δ² h²` -/
theorem τ_sq_le : S.τ ^ 2 ≤ P.cΔ ^ 2 * S.h ^ 2 := by
  rw [← mul_pow]; exact pow_le_pow_left₀ S.τ_pos.le S.τ_le_h 2

theorem h_sq_le_one : S.h ^ 2 ≤ 1 := pow_le_one₀ S.h_pos.le S.h_le_one

/-! ### nonnegativity -/

theorem nQ_nonneg (u : X) : 0 ≤ S.nQ u := sum_nonneg fun n _ => (S.Q n).nonneg u
theorem nE_nonneg (u : X) : 0 ≤ S.nE u := sum_nonneg fun n _ => (S.E n).nonneg u
theorem gE_nonneg (u : X) : 0 ≤ S.gE u := sum_nonneg fun n _ => (S.Eg n).nonneg u
theorem Jh_nonneg (u : X) : 0 ≤ S.Jh u := sum_nonneg fun n _ => (S.j n).nonneg u
theorem nbd_nonneg (u : X) : 0 ≤ S.nbd u := sum_nonneg fun n _ => (S.bd n).nonneg u
theorem nΓ_nonneg (u : X) : 0 ≤ S.nΓ u := sum_nonneg fun n _ => (S.Γ n).nonneg _
theorem TT_nonneg (u : X) : 0 ≤ S.TT u := sum_nonneg fun _ _ => (S.Om _).nonneg _
theorem jn2_nonneg (u : X) : 0 ≤ S.jn2 u :=
  add_nonneg (sum_nonneg fun n _ => (S.Om n).nonneg _) ((S.Om _).nonneg _)
theorem cj2_nonneg (u : X) : 0 ≤ S.cj2 u := by
  have := S.jn2_nonneg u; have := S.nQ_nonneg u; have := S.nΓ_nonneg u
  have := S.Jh_nonneg u; have := P.hγN
  unfold cj2; positivity
theorem tn2_nonneg (u : X) : 0 ≤ S.tn2 u := by
  have := S.jn2_nonneg u; have := S.nQ_nonneg u; have := S.nΓ_nonneg u
  have := S.nQ_nonneg (S.L u); have := P.hγN; have := S.h_pos
  unfold tn2; positivity
theorem tnj2_nonneg (u : X) : 0 ≤ S.tnj2 u :=
  add_nonneg (S.tn2_nonneg u) (S.Jh_nonneg u)
theorem tnstar2_nonneg (u : X) : 0 ≤ S.tnstar2 u := by
  have := S.tn2_nonneg u; have := S.nE_nonneg u; have := S.gE_nonneg u
  have := S.TT_nonneg u; have := S.h_pos; have := S.hinv_pos
  unfold tnstar2; positivity

theorem tn2_le_tnj2 (u : X) : S.tn2 u ≤ S.tnj2 u := by
  have := S.Jh_nonneg u; unfold tnj2; linarith
theorem tn2_le_tnstar2 (u : X) : S.tn2 u ≤ S.tnstar2 u := by
  have h1 := S.nE_nonneg u; have h2 := S.gE_nonneg u; have h3 := S.TT_nonneg u
  have := S.h_pos; have := S.hinv_pos
  have p1 : 0 ≤ S.h⁻¹ * S.nE u := by positivity
  have p2 : 0 ≤ S.h * S.gE u := by positivity
  unfold tnstar2; linarith
/-- `|||U|||_j² = h ‖LU‖² + 𝒩(U)` -/
theorem tnj2_eq (u : X) : S.tnj2 u = S.h * S.nQ (S.L u) + S.cj2 u := by
  unfold tnj2 tn2 cj2; ring
theorem cj2_le_tnj2 (u : X) : S.cj2 u ≤ S.tnj2 u := by
  have := S.nQ_nonneg (S.L u); have := S.h_pos
  have : 0 ≤ S.h * S.nQ (S.L u) := by positivity
  rw [tnj2_eq]; linarith
theorem nQ_le_cj2 (u : X) : S.nQ u ≤ S.cj2 u := by
  have := S.jn2_nonneg u; have := S.nΓ_nonneg u; have := S.Jh_nonneg u; have := P.hγN
  have : 0 ≤ P.γN * S.nΓ u := by positivity
  unfold cj2; linarith
theorem Jh_le_cj2 (u : X) : S.Jh u ≤ S.cj2 u := by
  have := S.jn2_nonneg u; have := S.nΓ_nonneg u; have := S.nQ_nonneg u; have := P.hγN
  have : 0 ≤ P.γN * S.nΓ u := by positivity
  unfold cj2; linarith
theorem jn2_le_cj2 (u : X) : S.jn2 u ≤ S.cj2 u := by
  have := S.Jh_nonneg u; have := S.nΓ_nonneg u; have := S.nQ_nonneg u; have := P.hγN
  have : 0 ≤ P.γN * S.nΓ u := by positivity
  unfold cj2; linarith
theorem γnΓ_le_cj2 (u : X) : P.γN * S.nΓ u ≤ S.cj2 u := by
  have := S.Jh_nonneg u; have := S.jn2_nonneg u; have := S.nQ_nonneg u
  unfold cj2; linarith
theorem nQ_Jh_le_cj2 (u : X) : S.nQ u + S.Jh u ≤ S.cj2 u := by
  have := S.jn2_nonneg u; have := S.nΓ_nonneg u; have := P.hγN
  have : 0 ≤ P.γN * S.nΓ u := by positivity
  unfold cj2; linarith

theorem nQ_le_nE (u : X) : S.nQ u ≤ S.nE u := sum_le_sum fun n _ => S.Q_le_E n u
theorem nΓ_le_nbd (u : X) : S.nΓ u ≤ S.nbd u := sum_le_sum fun n _ => S.trρ_le n u

/-! ### the discrete operator `L_h` -/

theorem Lh_apply (u : X) : S.Lh u = S.dt u + S.Osw (S.Wop u) := rfl

theorem Lh_mem {u : X} (hu : u ∈ S.Wh) : S.Lh u ∈ S.Wh :=
  S.Wh.add_mem (S.dt_mem u hu) (S.Osw_mem _ (S.Wop_mem u hu))

/-- `LU - L_h U = (w - w_1)·∇U + (Id - 𝒪_h) W` (proof of `lem:LLh`) -/
theorem L_sub_Lh (u : X) : S.L u - S.Lh u = S.Rw u + (S.Wop u - S.Osw (S.Wop u)) := by
  rw [S.L_eq, Lh_apply]; abel

/-- `(Id - 𝒪_h) W` is a piecewise polynomial in space -/
theorem osw_diff_mem {u : X} (hu : u ∈ S.Wh) : S.Wop u - S.Osw (S.Wop u) ∈ S.Ws :=
  S.Ws.sub_mem (S.Wd_le_Ws (S.Wop_mem u hu))
    (S.Wd_le_Ws (S.Wh_le_Wd (S.Osw_mem _ (S.Wop_mem u hu))))

/-! ### slab-wise consequences -/

/-- `eq:gp2`: discrete trace inequality in time. -/
theorem trace_time_disc (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.Om n (S.bot n u) (S.bot n u) + S.Om (n + 1) (S.top n u) (S.top n u)
      ≤ P.K1 * S.τ⁻¹ * S.E n u u := by
  have hC := P.C_pos; have hτ := S.τ_pos; have hτi := S.τinv_pos
  have h1 := S.trace_time n u
  have h2 := S.inv_time n u hu
  have e : S.τ * S.E n (S.dt u) (S.dt u) = S.τ⁻¹ * (S.τ ^ 2 * S.E n (S.dt u) (S.dt u)) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left h2 hτi.le
  have h4 : S.τ⁻¹ * S.E n u u + S.τ * S.E n (S.dt u) (S.dt u)
      ≤ S.τ⁻¹ * S.E n u u + S.τ⁻¹ * (P.C * S.E n u u) := by rw [e]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hC.le
  unfold Consts.K1
  linarith

/-- last statement of `lem:trace`: trace inequality for piecewise polynomials in space. -/
theorem trace_poly (n : ℕ) {v : X} (hv : v ∈ S.Ws) :
    S.bd n v v ≤ P.K1 * S.h⁻¹ * S.E n v v := by
  have hC := P.C_pos; have hh := S.h_pos; have hhi := S.hinv_pos
  have h1 := S.trace1 n v
  have h2 := S.inv_space n v hv
  have e : S.h * S.Eg n v v = S.h⁻¹ * (S.h ^ 2 * S.Eg n v v) := by field_simp
  have h3 := mul_le_mul_of_nonneg_left h2 hhi.le
  have h4 : S.h⁻¹ * S.E n v v + S.h * S.Eg n v v
      ≤ S.h⁻¹ * S.E n v v + S.h⁻¹ * (P.C * S.E n v v) := by rw [e]; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hC.le
  unfold Consts.K1
  linarith

/-- `eq:trace2`. -/
theorem trace2 (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.bd n u u ≤ P.Ktr * S.h⁻¹ * (S.Q n u u + S.h * S.j n u u) := by
  have hK := P.K1_pos; have hhi := S.hinv_pos
  have h1 := S.trace_poly n (S.Wd_le_Ws (S.Wh_le_Wd hu))
  have h2 := mul_le_mul_of_nonneg_left (S.gp1 n u hu) (by positivity : 0 ≤ P.K1 * S.h⁻¹)
  unfold Consts.Ktr
  linarith

/-- **`lem:coef`** (for `W = w_1·∇U + AU`): `h² j(W,W) ≲ j(U,U) + h ‖U‖²_{Q^h}`. -/
theorem coef_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h ^ 2 * S.j n (S.Wop u) (S.Wop u) ≤ P.Kco * (S.j n u u + S.h * S.Q n u u) := by
  have hC := P.C_pos; have hh := S.h_pos; have hh1 := S.h_le_one
  have hj := (S.j n).nonneg u; have hQ := (S.Q n).nonneg u; have hE := (S.E n).nonneg u
  have a0 := mul_le_mul_of_nonneg_left (S.coef n u hu) (sq_nonneg S.h)
  have a1 := S.gp4_x n u hu
  have a2 := S.inv_space n u (S.Wd_le_Ws (S.Wh_le_Wd hu))
  have a3 := S.gp1 n u hu
  have b1 := mul_le_mul_of_nonneg_left a1 hC.le
  have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ P.C * S.h)
  have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ P.C * S.h * P.C)
  have hhj : S.h * (S.h * S.j n u u) ≤ S.j n u u := by
    have : S.h * S.h ≤ 1 := by nlinarith
    calc S.h * (S.h * S.j n u u) = (S.h * S.h) * S.j n u u := by ring
      _ ≤ 1 * S.j n u u := mul_le_mul_of_nonneg_right this hj
      _ = S.j n u u := one_mul _
  have b4 := mul_le_mul_of_nonneg_left hhj (by positivity : 0 ≤ P.C ^ 3)
  have b5 : 0 ≤ P.C ^ 2 * (S.h * S.Q n u u) := by positivity
  unfold Consts.Kco
  nlinarith [a0, b1, b2, b3, b4, b5]

/-- **`lem:LLh`**, slab-wise: `h ‖LU - L_h U‖²_{E} ≤ C_L (‖U‖²_{Q^h} + j(U,U))`. -/
theorem LLh_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h * S.E n (S.L u - S.Lh u) (S.L u - S.Lh u) ≤ P.KL * (S.Q n u u + S.j n u u) := by
  have hC := P.C_pos; have hh := S.h_pos; have hh1 := S.h_le_one; have hKco := P.Kco_pos
  have hj := (S.j n).nonneg u; have hQ := (S.Q n).nonneg u; have hE := (S.E n).nonneg u
  rw [S.L_sub_Lh]
  have a0 := mul_le_mul_of_nonneg_left
    ((S.E n).add_sq_le (S.Rw u) (S.Wop u - S.Osw (S.Wop u))) hh.le
  have a1 := mul_le_mul_of_nonneg_left (S.Rw_le n u) (by positivity : 0 ≤ 2 * S.h)
  have a2 := mul_le_mul_of_nonneg_left
    (S.inv_space n u (S.Wd_le_Ws (S.Wh_le_Wd hu))) (by positivity : 0 ≤ 2 * P.C)
  have a3 := mul_le_mul_of_nonneg_left (S.gp1 n u hu) (by positivity : 0 ≤ 2 * P.C * P.C)
  have a4 := mul_le_mul_of_nonneg_left (S.osw n _ (S.Wop_mem u hu))
    (by positivity : 0 ≤ 2 * S.h)
  have a5 := mul_le_mul_of_nonneg_left (S.coef_le n hu) (by positivity : 0 ≤ 2 * P.C)
  have hhj : S.h * S.j n u u ≤ S.j n u u := mul_le_of_le_one_left hj hh1
  have hhQ : S.h * S.Q n u u ≤ S.Q n u u := mul_le_of_le_one_left hQ hh1
  have a6 := mul_le_mul_of_nonneg_left hhj (by positivity : 0 ≤ 2 * P.C * P.C * P.C)
  have a7 := mul_le_mul_of_nonneg_left hhQ (by positivity : 0 ≤ 2 * P.C * P.Kco)
  unfold Consts.KL
  nlinarith [a0, a1, a2, a3, a4, a5, a6, a7]

/-- **`eq:LhJ`**, slab-wise: `h² j(L_h U, L_h U) ≤ C_J (j(U,U) + h ‖U‖²_{Q^h})`. -/
theorem LhJ_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h ^ 2 * S.j n (S.Lh u) (S.Lh u) ≤ P.KJ * (S.j n u u + S.h * S.Q n u u) := by
  have hC := P.C_pos; have hh := S.h_pos; have hKco := P.Kco_pos; have hcΔ := P.cΔ_pos
  have hhi := S.hinv_pos
  have hj := (S.j n).nonneg u; have hQ := (S.Q n).nonneg u
  have hjdt := (S.j n).nonneg (S.dt u)
  set W := S.Wop u with hW
  set D := W - S.Osw W with hD
  have e : S.Lh u = (S.dt u + W) - D := by rw [Lh_apply, hD]; abel
  have s1 := (S.j n).sub_sq_le (S.dt u + W) D
  have s2 := (S.j n).add_sq_le (S.dt u) W
  rw [← e] at s1
  have s3 : S.j n (S.Lh u) (S.Lh u)
      ≤ 4 * S.j n (S.dt u) (S.dt u) + 4 * S.j n W W + 2 * S.j n D D := by linarith
  have a0 := mul_le_mul_of_nonneg_left s3 (sq_nonneg S.h)
  -- `∂_t U`
  have t1 : S.h ^ 2 * S.j n (S.dt u) (S.dt u) ≤ P.cΔ ^ 2 * (P.C * S.j n u u) := by
    calc S.h ^ 2 * S.j n (S.dt u) (S.dt u)
        ≤ P.cΔ ^ 2 * S.τ ^ 2 * S.j n (S.dt u) (S.dt u) :=
          mul_le_mul_of_nonneg_right S.h_sq_le hjdt
      _ = P.cΔ ^ 2 * (S.τ ^ 2 * S.j n (S.dt u) (S.dt u)) := by ring
      _ ≤ P.cΔ ^ 2 * (P.C * S.j n u u) :=
          mul_le_mul_of_nonneg_left (S.gp4_t n u hu) (sq_nonneg _)
  -- `W`
  have t2 := S.coef_le n hu
  -- `(Id - 𝒪_h) W`
  have t3 : S.h ^ 2 * S.j n D D ≤ P.C ^ 2 * (S.h ^ 2 * S.j n W W) := by
    have p1 := S.patch n D (S.osw_diff_mem hu)
    have p2 := S.osw n W (S.Wop_mem u hu)
    have p3 := mul_le_mul_of_nonneg_left p2 (by positivity : 0 ≤ P.C * S.h⁻¹)
    have e2 : P.C * S.h⁻¹ * (P.C * S.h * S.j n W W) = P.C ^ 2 * S.j n W W := by
      field_simp
    rw [e2] at p3
    have p4 := mul_le_mul_of_nonneg_left (p1.trans p3) (sq_nonneg S.h)
    linarith
  have t4 := mul_le_mul_of_nonneg_left t2 (by positivity : 0 ≤ P.C ^ 2)
  have b5 : 0 ≤ 4 * P.C * P.cΔ ^ 2 * (S.h * S.Q n u u) := by positivity
  unfold Consts.KJ
  nlinarith [a0, t1, t2, t3, t4, b5]

/-- **`eq:LhL2`**, slab-wise. -/
theorem LhL2_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h * S.Q n (S.Lh u) (S.Lh u)
      ≤ 2 * (S.h * S.Q n (S.L u) (S.L u)) + 2 * P.KL * (S.Q n u u + S.j n u u) := by
  have hh := S.h_pos
  have e : S.Lh u = S.L u - (S.L u - S.Lh u) := by abel
  have s1 := (S.Q n).sub_sq_le (S.L u) (S.L u - S.Lh u)
  rw [← e] at s1
  have s2 := S.Q_le_E n (S.L u - S.Lh u)
  have s3 := mul_le_mul_of_nonneg_left (s1.trans (by linarith :
    2 * S.Q n (S.L u) (S.L u) + 2 * S.Q n (S.L u - S.Lh u) (S.L u - S.Lh u)
      ≤ 2 * S.Q n (S.L u) (S.L u) + 2 * S.E n (S.L u - S.Lh u) (S.L u - S.Lh u))) hh.le
  have s4 := S.LLh_le n hu
  linarith

/-- the reverse of `eq:LhL2` (used at the end of the proof of `thm:infsup`). -/
theorem LL2_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h * S.Q n (S.L u) (S.L u)
      ≤ 2 * (S.h * S.Q n (S.Lh u) (S.Lh u)) + 2 * P.KL * (S.Q n u u + S.j n u u) := by
  have hh := S.h_pos
  have e : S.L u = S.Lh u + (S.L u - S.Lh u) := by abel
  have s1 := (S.Q n).add_sq_le (S.Lh u) (S.L u - S.Lh u)
  rw [← e] at s1
  have s2 := S.Q_le_E n (S.L u - S.Lh u)
  have s3 := mul_le_mul_of_nonneg_left (s1.trans (by linarith :
    2 * S.Q n (S.Lh u) (S.Lh u) + 2 * S.Q n (S.L u - S.Lh u) (S.L u - S.Lh u)
      ≤ 2 * S.Q n (S.Lh u) (S.Lh u) + 2 * S.E n (S.L u - S.Lh u) (S.L u - S.Lh u))) hh.le
  have s4 := S.LLh_le n hu
  linarith

/-- **`eq:LhE`**, slab-wise. -/
theorem LhE_le (n : ℕ) {u : X} (hu : u ∈ S.Wh) :
    S.h * S.E n (S.Lh u) (S.Lh u)
      ≤ P.KE * (S.h * S.Q n (S.L u) (S.L u) + S.Q n u u + S.j n u u) := by
  have hC := P.C_pos; have hh := S.h_pos; have hh1 := S.h_le_one
  have hKJ := P.KJ_pos; have hKL := P.KL_pos
  have hj := (S.j n).nonneg u; have hQ := (S.Q n).nonneg u
  have hQL := (S.Q n).nonneg (S.L u)
  have a1 := mul_le_mul_of_nonneg_left (S.gp1 n _ (S.Lh_mem hu)) hh.le
  have a2 := S.LhJ_le n hu
  have a3 := S.LhL2_le n hu
  have hhQ : S.h * S.Q n u u ≤ S.Q n u u := mul_le_of_le_one_left hQ hh1
  have a4 := mul_le_mul_of_nonneg_left hhQ hKJ.le
  have a5 : S.h ^ 2 * S.j n (S.Lh u) (S.Lh u) + S.h * S.Q n (S.Lh u) (S.Lh u)
      ≤ (P.KJ + 2 * P.KL + 2) * (S.h * S.Q n (S.L u) (S.L u) + S.Q n u u + S.j n u u) := by
    have : 0 ≤ S.h * S.Q n (S.L u) (S.L u) := by positivity
    nlinarith [a2, a3, a4, mul_nonneg hKJ.le this, mul_nonneg hKL.le this,
      mul_nonneg hKJ.le hQ, mul_nonneg hKL.le hQ, mul_nonneg hKJ.le hj]
  have a6 := mul_le_mul_of_nonneg_left a5 hC.le
  unfold Consts.KE
  nlinarith [a1, a6]

/-! ### global versions -/

/-- `eq:gp1`, summed: `‖U‖²_{E(Q^h)} ≲ h J(U,U) + ‖U‖²_{Q^h}`. -/
theorem nE_le {u : X} (hu : u ∈ S.Wh) : S.nE u ≤ P.C * (S.h * S.Jh u + S.nQ u) := by
  unfold nE Jh nQ
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun n _ => S.gp1 n u hu

/-- `‖U‖²_{E(Q^h)} ≲ ‖U‖²_{Q^h} + J(U,U)` (using `h ≤ 1`). -/
theorem nE_le' {u : X} (hu : u ∈ S.Wh) : S.nE u ≤ P.C * (S.nQ u + S.Jh u) := by
  have h1 := S.nE_le hu
  have hJ := S.Jh_nonneg u
  have h2 : S.h * S.Jh u ≤ S.Jh u := mul_le_of_le_one_left hJ S.h_le_one
  have h3 := mul_le_mul_of_nonneg_left h2 P.C_pos.le
  linarith

theorem nbd_le_poly {v : X} (hv : v ∈ S.Ws) : S.nbd v ≤ P.K1 * S.h⁻¹ * S.nE v := by
  unfold nbd nE
  rw [mul_sum]
  exact sum_le_sum fun n _ => S.trace_poly n hv

/-- `eq:trace2`, summed. -/
theorem nbd_le {u : X} (hu : u ∈ S.Wh) :
    S.nbd u ≤ P.Ktr * S.h⁻¹ * (S.nQ u + S.h * S.Jh u) := by
  unfold nbd nQ Jh
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun n _ => S.trace2 n hu

/-- `eq:trace1`, summed. -/
theorem nbd_le_cont (u : X) : S.nbd u ≤ P.C * (S.h⁻¹ * S.nE u + S.h * S.gE u) := by
  unfold nbd nE gE
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun n _ => S.trace1 n u

/-- **`lem:LLh`**: `h ‖LU - L_h U‖²_{E(Q^h)} ≤ C_L (‖U‖²_{Q^h} + J(U,U))`. -/
theorem LLh {u : X} (hu : u ∈ S.Wh) :
    S.h * S.nE (S.L u - S.Lh u) ≤ P.KL * (S.nQ u + S.Jh u) := by
  unfold nE nQ Jh
  rw [mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun n _ => S.LLh_le n hu

/-- **`eq:LhJ`**: `h² J(L_h U, L_h U) ≤ C_J (J(U,U) + h ‖U‖²_{Q^h})`. -/
theorem LhJ {u : X} (hu : u ∈ S.Wh) :
    S.h ^ 2 * S.Jh (S.Lh u) ≤ P.KJ * (S.Jh u + S.h * S.nQ u) := by
  unfold nQ Jh
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun n _ => S.LhJ_le n hu

/-- **`eq:LhL2`**. -/
theorem LhL2 {u : X} (hu : u ∈ S.Wh) :
    S.h * S.nQ (S.Lh u) ≤ 2 * (S.h * S.nQ (S.L u)) + 2 * P.KL * (S.nQ u + S.Jh u) := by
  unfold nQ Jh
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => S.LhL2_le n hu

theorem LL2 {u : X} (hu : u ∈ S.Wh) :
    S.h * S.nQ (S.L u) ≤ 2 * (S.h * S.nQ (S.Lh u)) + 2 * P.KL * (S.nQ u + S.Jh u) := by
  unfold nQ Jh
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => S.LL2_le n hu

/-- **`eq:LhE`**: `h ‖L_h U‖²_{E(Q^h)} ≲ |||U|||_j²`. -/
theorem LhE {u : X} (hu : u ∈ S.Wh) : S.h * S.nE (S.Lh u) ≤ P.KE * S.tnj2 u := by
  have h1 : S.h * S.nE (S.Lh u) ≤ P.KE * (S.h * S.nQ (S.L u) + S.nQ u + S.Jh u) := by
    unfold nE nQ Jh
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    exact sum_le_sum fun n _ => S.LhE_le n hu
  have h2 : S.h * S.nQ (S.L u) + S.nQ u + S.Jh u ≤ S.tnj2 u := by
    have := S.jn2_nonneg u; have := S.nΓ_nonneg u; have := P.hγN
    have : 0 ≤ P.γN * S.nΓ u := by positivity
    unfold tnj2 tn2; linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 P.KE_pos.le)

/-! ### temporal traces and the jump seminorm -/

theorem sum_prev_eq (v : X) :
    ∑ n ∈ range S.N, S.Om n (S.prev n v) (S.prev n v) + S.Om S.N (S.prev S.N v) (S.prev S.N v)
      = S.TT v := by
  have hp2 := sum_range_succ (fun k => S.Om k (S.prev k v) (S.prev k v)) S.N
  beta_reduce at hp2
  rw [← hp2, sum_range_succ']
  simp [prev, TT]

/-- `⟦V⟧² ≤ 2 ∑_n (‖V_+^n‖² + ‖V_-^{n+1}‖²)`. -/
theorem jn2_le_traces (v : X) :
    S.jn2 v ≤ 2 * ∑ n ∈ range S.N, (S.Om n (S.bot n v) (S.bot n v)
        + S.Om (n + 1) (S.top n v) (S.top n v)) := by
  have hp := S.sum_prev_eq v
  have h1 : ∑ n ∈ range S.N, S.Om n (S.tjump n v) (S.tjump n v)
      ≤ 2 * ∑ n ∈ range S.N, S.Om n (S.bot n v) (S.bot n v)
        + 2 * ∑ n ∈ range S.N, S.Om n (S.prev n v) (S.prev n v) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n _ => (S.Om n).sub_sq_le _ _
  have h3 := (S.Om S.N).nonneg (S.prev S.N v)
  have h4 : 0 ≤ ∑ n ∈ range S.N, S.Om n (S.prev n v) (S.prev n v) :=
    sum_nonneg fun n _ => (S.Om n).nonneg _
  unfold jn2
  rw [sum_add_distrib]
  unfold TT at hp
  linarith

/-- `⟦V⟧² + ∑_n ‖V_-^n‖² ≤ 3 ∑_n (‖V_+^n‖² + ‖V_-^{n+1}‖²)` (proof of `thm:apriori`). -/
theorem jn2_TT_le_traces (v : X) :
    S.jn2 v + S.TT v ≤ 3 * ∑ n ∈ range S.N, (S.Om n (S.bot n v) (S.bot n v)
        + S.Om (n + 1) (S.top n v) (S.top n v)) := by
  have h1 := S.jn2_le_traces v
  have h2 : S.TT v ≤ ∑ n ∈ range S.N, (S.Om n (S.bot n v) (S.bot n v)
        + S.Om (n + 1) (S.top n v) (S.top n v)) := by
    unfold TT
    exact sum_le_sum fun n _ => by have := (S.Om n).nonneg (S.bot n v); linarith
  linarith

/-- `eq:gp2`, summed. -/
theorem traces_le {u : X} (hu : u ∈ S.Wh) :
    ∑ n ∈ range S.N, (S.Om n (S.bot n u) (S.bot n u) + S.Om (n + 1) (S.top n u) (S.top n u))
      ≤ P.K1 * S.τ⁻¹ * S.nE u := by
  unfold nE
  rw [mul_sum]
  exact sum_le_sum fun n _ => S.trace_time_disc n hu

/-! ### quadratic-form calculus for the norms -/

theorem nQ_add_le (x y : X) : S.nQ (x + y) ≤ 2 * S.nQ x + 2 * S.nQ y := by
  unfold nQ
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => (S.Q n).add_sq_le _ _
theorem Jh_add_le (x y : X) : S.Jh (x + y) ≤ 2 * S.Jh x + 2 * S.Jh y := by
  unfold Jh
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => (S.j n).add_sq_le _ _
theorem nΓ_add_le (x y : X) : S.nΓ (x + y) ≤ 2 * S.nΓ x + 2 * S.nΓ y := by
  unfold nΓ
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ => (S.Γ n).add_sq_le_map S.trρ x y
theorem jn2_add_le (x y : X) : S.jn2 (x + y) ≤ 2 * S.jn2 x + 2 * S.jn2 y := by
  unfold jn2
  have h1 : ∑ n ∈ range S.N, S.Om n (S.tjump n (x + y)) (S.tjump n (x + y))
      ≤ 2 * ∑ n ∈ range S.N, S.Om n (S.tjump n x) (S.tjump n x)
        + 2 * ∑ n ∈ range S.N, S.Om n (S.tjump n y) (S.tjump n y) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n _ => (S.Om n).add_sq_le_map (S.tjump n) x y
  have h2 := (S.Om S.N).add_sq_le_map (S.prev S.N) x y
  linarith
theorem tnj2_add_le (x y : X) : S.tnj2 (x + y) ≤ 2 * S.tnj2 x + 2 * S.tnj2 y := by
  have hγ := P.hγN; have hh := S.h_pos
  have h1 := mul_le_mul_of_nonneg_left (S.nQ_add_le (S.L x) (S.L y)) hh.le
  rw [← map_add] at h1
  have h2 := S.nQ_add_le x y
  have h3 := S.jn2_add_le x y
  have h4 := mul_le_mul_of_nonneg_left (S.nΓ_add_le x y) hγ.le
  have h5 := S.Jh_add_le x y
  unfold tnj2 tn2
  linarith
theorem tn2_add_le (x y : X) : S.tn2 (x + y) ≤ 2 * S.tn2 x + 2 * S.tn2 y := by
  have hγ := P.hγN; have hh := S.h_pos
  have h1 := mul_le_mul_of_nonneg_left (S.nQ_add_le (S.L x) (S.L y)) hh.le
  rw [← map_add] at h1
  have h2 := S.nQ_add_le x y
  have h3 := S.jn2_add_le x y
  have h4 := mul_le_mul_of_nonneg_left (S.nΓ_add_le x y) hγ.le
  unfold tn2
  linarith

theorem nQ_smul (c : ℝ) (u : X) : S.nQ (c • u) = c ^ 2 * S.nQ u := by
  unfold nQ; rw [mul_sum]; exact sum_congr rfl fun n _ => (S.Q n).smul_sq c u
theorem nE_smul (c : ℝ) (u : X) : S.nE (c • u) = c ^ 2 * S.nE u := by
  unfold nE; rw [mul_sum]; exact sum_congr rfl fun n _ => (S.E n).smul_sq c u
theorem Jh_smul (c : ℝ) (u : X) : S.Jh (c • u) = c ^ 2 * S.Jh u := by
  unfold Jh; rw [mul_sum]; exact sum_congr rfl fun n _ => (S.j n).smul_sq c u
theorem nΓ_smul (c : ℝ) (u : X) : S.nΓ (c • u) = c ^ 2 * S.nΓ u := by
  unfold nΓ; rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_smul]; exact (S.Γ n).smul_sq c _
theorem jn2_smul (c : ℝ) (u : X) : S.jn2 (c • u) = c ^ 2 * S.jn2 u := by
  unfold jn2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_add, mul_sum]
  congr 1
  · refine sum_congr rfl fun n _ => ?_; ring
  · ring
theorem tn2_smul (c : ℝ) (u : X) : S.tn2 (c • u) = c ^ 2 * S.tn2 u := by
  unfold tn2
  rw [map_smul, nQ_smul, nQ_smul, jn2_smul, nΓ_smul]
  ring
theorem tnj2_smul (c : ℝ) (u : X) : S.tnj2 (c • u) = c ^ 2 * S.tnj2 u := by
  unfold tnj2
  rw [tn2_smul, Jh_smul]
  ring

end Setting

end StWave
