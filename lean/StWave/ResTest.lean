import StWave.SymTest2

/-!
# `lem:restest` (testing with the discrete residual) and `lem:testbound`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

namespace Consts

variable (P : Consts)

/-- `C^B` of `lem:restest`; `C^B ≲ 1 + γ_N + γ_N⁻¹`. -/
noncomputable def KB : ℝ :=
  1 / 2 * P.KL + 3 / 4 * P.KJ + 1 / 2 + 2 * (P.K1 * P.cΔ * P.C)
    + 4 * P.Ktr * (P.γN⁻¹ + P.γN)

theorem KB_pos : 0 < P.KB := by
  have := P.KL_pos; have := P.KJ_pos; have := P.K1_pos; have := P.cΔ_pos; have := P.C_pos
  have := P.Ktr_pos; have := P.hγN
  have : 0 < P.γN⁻¹ := inv_pos.2 P.hγN
  unfold KB; positivity

/-- constant of the first estimate of `lem:testbound`; `≲ 1 + γ_N`. -/
noncomputable def Kty : ℝ :=
  P.C ^ 2 * (P.cΔ ^ 2 + 1) * P.KE + (2 + 2 * P.KL) + 2 * P.K1 * P.cΔ * P.KE
    + P.γN * P.Ktr * (2 + 2 * P.KL + P.KJ) + P.KJ

theorem Kty_pos : 0 < P.Kty := by
  have := P.KL_pos; have := P.KJ_pos; have := P.K1_pos; have := P.cΔ_pos; have := P.C_pos
  have := P.Ktr_pos; have := P.hγN; have := P.KE_pos
  unfold Kty; positivity

end Consts

namespace Setting

variable (S : Setting P X Bs Ts)

theorem Nb_smul_right (c : ℝ) (u v : X) : S.Nb u (c • v) = c * S.Nb u v := by
  unfold Nb
  simp only [map_smul, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun n _ => ?_; ring

theorem nbd_smul (c : ℝ) (u : X) : S.nbd (c • u) = c ^ 2 * S.nbd u := by
  unfold nbd; rw [mul_sum]; exact sum_congr rfl fun n _ => (S.bd n).smul_sq c u

/-- `eq:LhJ` with `h ≤ 1`. -/
theorem LhJ' {u : X} (hu : u ∈ S.Wh) :
    S.h ^ 2 * S.Jh (S.Lh u) ≤ P.KJ * (S.Jh u + S.nQ u) := by
  have h1 := S.LhJ hu
  have h2 : S.h * S.nQ u ≤ S.nQ u := mul_le_of_le_one_left (S.nQ_nonneg u) S.h_le_one
  have h3 := mul_le_mul_of_nonneg_left h2 P.KJ_pos.le
  linarith

/-- `h² Δt⁻¹ ≤ c_Δ h` -/
theorem h_sq_τinv_le : S.h ^ 2 * S.τ⁻¹ ≤ P.cΔ * S.h := by
  have hh := S.h_pos
  have h1 := mul_le_mul_of_nonneg_left S.τinv_le (sq_nonneg S.h)
  have e : S.h ^ 2 * (P.cΔ * S.h⁻¹) = P.cΔ * S.h := by field_simp
  linarith

/-- `h² ∑_n (‖(L_h U)_+^n‖² + ‖(L_h U)_-^{n+1}‖²) ≲ h ‖L_h U‖²_E`
(proof of `lem:testbound` (iv) and of the jump terms in `lem:restest`) -/
theorem traces_Lh_le {u : X} (hu : u ∈ S.Wh) :
    S.h ^ 2 * ∑ n ∈ range S.N, (S.Om n (S.bot n (S.Lh u)) (S.bot n (S.Lh u))
        + S.Om (n + 1) (S.top n (S.Lh u)) (S.top n (S.Lh u)))
      ≤ P.K1 * P.cΔ * (S.h * S.nE (S.Lh u)) := by
  have hK1 := P.K1_pos
  have hE := S.nE_nonneg (S.Lh u)
  have a1 := mul_le_mul_of_nonneg_left (S.traces_le (S.Lh_mem hu)) (sq_nonneg S.h)
  have a2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right S.h_sq_τinv_le hE) hK1.le
  linarith

/-- **`lem:restest`**, `eq:restest`. -/
theorem restest {u : X} (hu : u ∈ S.Wh) :
    1 / 4 * (S.h * S.nQ (S.Lh u)) - P.KB * S.cj2 u ≤ S.BJ u (S.h • S.Lh u) := by
  have hh := S.h_pos; have hhi := S.hinv_pos; have hC := P.C_pos
  have hK1 := P.K1_pos; have hcΔ := P.cΔ_pos; have hKtr := P.Ktr_pos
  have hKJ := P.KJ_pos; have hKL := P.KL_pos
  have hγ := P.hγN
  have hγi : 0 < P.γN⁻¹ := inv_pos.2 hγ
  set l := S.Lh u with hl
  have hlm : l ∈ S.Wh := S.Lh_mem hu
  have hnl := S.nQ_nonneg l
  have hJl := S.LhJ' hu
  -- volume term
  have eV : ∑ n ∈ range S.N, S.Q n (S.L u) l
      = S.nQ l + ∑ n ∈ range S.N, S.Q n (S.L u - l) l := by
    unfold Setting.nQ; rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [map_sub, LinearMap.sub_apply]; ring
  have Y1 : -(1 * S.nQ (S.L u - l) + 1⁻¹ * S.nQ l)
      ≤ 2 * ∑ n ∈ range S.N, S.Q n (S.L u - l) l :=
    SemiIP.sum_young (range S.N) S.Q (fun _ => S.L u - l) (fun _ => l) one_pos
  rw [inv_one, one_mul, one_mul] at Y1
  have hV : 1 / 2 * (S.h * S.nQ l) - 1 / 2 * (P.KL * (S.nQ u + S.Jh u))
      ≤ S.h * ∑ n ∈ range S.N, S.Q n (S.L u) l := by
    rw [eV]
    have v1 := S.LLh hu
    have v2 := mul_le_mul_of_nonneg_left (S.nQ_le_nE (S.L u - l)) hh.le
    have v3 := mul_le_mul_of_nonneg_left Y1 hh.le
    linarith
  -- ghost penalty
  have Y2 : -(S.h⁻¹ * S.Jh u + S.h⁻¹⁻¹ * S.Jh l) ≤ 2 * S.Jb u l :=
    SemiIP.sum_young (range S.N) S.j (fun _ => u) (fun _ => l) hhi
  rw [inv_inv] at Y2
  have hG : -(1 / 2 * S.Jh u) - 1 / 2 * (P.KJ * (S.Jh u + S.nQ u)) ≤ S.h * S.Jb u l := by
    have g1 := mul_le_mul_of_nonneg_left Y2 hh.le
    have e : S.h * -(S.h⁻¹ * S.Jh u + S.h * S.Jh l) = -(S.Jh u) - S.h ^ 2 * S.Jh l := by
      field_simp; ring
    rw [e] at g1
    linarith
  -- jump terms
  set C2 := P.K1 * P.cΔ * P.C with hC2
  have hC2p : 0 < C2 := by positivity
  have hs : 0 < 4 * C2 * S.h⁻¹ := by positivity
  have Y3 := SemiIP.sum_young (range S.N) S.Om (fun n => S.tjump n u)
    (fun n => S.bot n l) hs
  beta_reduce at Y3
  have a1 : ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.tjump n u) ≤ S.jn2 u := by
    have := (S.Om S.N).nonneg (S.prev S.N u)
    unfold Setting.jn2; linarith
  have a2 : S.h ^ 2 * ∑ n ∈ range S.N, S.Om n (S.bot n l) (S.bot n l)
      ≤ C2 * (P.KJ * (S.Jh u + S.nQ u) + S.h * S.nQ l) := by
    have b0 : ∑ n ∈ range S.N, S.Om n (S.bot n l) (S.bot n l)
        ≤ ∑ n ∈ range S.N, (S.Om n (S.bot n l) (S.bot n l)
          + S.Om (n + 1) (S.top n l) (S.top n l)) :=
      sum_le_sum fun n _ => by have := (S.Om (n + 1)).nonneg (S.top n l); linarith
    have b1 := mul_le_mul_of_nonneg_left b0 (sq_nonneg S.h)
    have b2 := S.traces_Lh_le hu
    have b3 := mul_le_mul_of_nonneg_left (S.nE_le hlm) hh.le
    have b4 : S.h * S.nE l ≤ P.C * (P.KJ * (S.Jh u + S.nQ u) + S.h * S.nQ l) := by
      have := mul_le_mul_of_nonneg_left hJl hC.le
      nlinarith
    have b5 := mul_le_mul_of_nonneg_left b4 (by positivity : 0 ≤ P.K1 * P.cΔ)
    rw [hC2]
    nlinarith
  have hJ : -(2 * C2 * S.jn2 u) - 1 / 8 * (P.KJ * (S.Jh u + S.nQ u) + S.h * S.nQ l)
      ≤ S.h * ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.bot n l) := by
    have j1 := mul_le_mul_of_nonneg_left Y3 hh.le
    have e : S.h * -(4 * C2 * S.h⁻¹ * ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.tjump n u)
          + (4 * C2 * S.h⁻¹)⁻¹ * ∑ n ∈ range S.N, S.Om n (S.bot n l) (S.bot n l))
        = -(4 * C2 * ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.tjump n u))
          - (4 * C2)⁻¹ * (S.h ^ 2 * ∑ n ∈ range S.N, S.Om n (S.bot n l) (S.bot n l)) := by
      field_simp; ring
    rw [e] at j1
    have j2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 4 * C2)
    have j3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ (4 * C2)⁻¹)
    have e2 : (4 * C2)⁻¹ * (C2 * (P.KJ * (S.Jh u + S.nQ u) + S.h * S.nQ l))
        = 1 / 4 * (P.KJ * (S.Jh u + S.nQ u) + S.h * S.nQ l) := by field_simp
    rw [e2] at j3
    linarith
  -- Nitsche term
  have hc : 0 < 8 * P.Ktr * (P.γN⁻¹ + P.γN) := by positivity
  have hN := S.Nb_le hc u ((-S.h) • l)
  rw [S.nbd_smul] at hN
  have a3 : (-S.h) ^ 2 * S.nbd l ≤ P.Ktr * (S.h * S.nQ l + P.KJ * (S.Jh u + S.nQ u)) := by
    have c1 := mul_le_mul_of_nonneg_left (S.nbd_le hlm) (sq_nonneg S.h)
    have e : S.h ^ 2 * (P.Ktr * S.h⁻¹ * (S.nQ l + S.h * S.Jh l))
        = P.Ktr * (S.h * S.nQ l + S.h ^ 2 * S.Jh l) := by field_simp
    rw [e] at c1
    have c2 := mul_le_mul_of_nonneg_left hJl hKtr.le
    have e2 : (-S.h) ^ 2 = S.h ^ 2 := by ring
    rw [e2]
    linarith
  have hNb : S.Nb u ((-S.h) • l)
      ≤ 4 * P.Ktr * (P.γN⁻¹ + P.γN) * (P.γN * S.nΓ u)
        + 1 / 8 * (S.h * S.nQ l + P.KJ * (S.Jh u + S.nQ u)) := by
    have n1 := mul_le_mul_of_nonneg_left a3
      (by positivity : 0 ≤ (8 * P.Ktr * (P.γN⁻¹ + P.γN))⁻¹ * (P.γN⁻¹ + P.γN))
    have e : (8 * P.Ktr * (P.γN⁻¹ + P.γN))⁻¹ * (P.γN⁻¹ + P.γN)
          * (P.Ktr * (S.h * S.nQ l + P.KJ * (S.Jh u + S.nQ u)))
        = 1 / 8 * (S.h * S.nQ l + P.KJ * (S.Jh u + S.nQ u)) := by field_simp
    rw [e] at n1
    linarith
  -- assembly
  have eB : S.BJ u (S.h • l)
      = S.h * ∑ n ∈ range S.N, S.Q n (S.L u) l
        + S.h * ∑ n ∈ range S.N, S.Om n (S.tjump n u) (S.bot n l)
        - S.Nb u ((-S.h) • l) + S.h * S.Jb u l := by
    rw [S.BJ_smul_right, S.Nb_smul_right]; unfold Setting.BJ Setting.Bh; ring
  have k1 := mul_le_mul_of_nonneg_left (S.nQ_Jh_le_cj2 u)
    (by positivity : 0 ≤ 1 / 2 * P.KL + 3 / 4 * P.KJ)
  have k2 := S.Jh_le_cj2 u
  have k3 := mul_le_mul_of_nonneg_left (S.jn2_le_cj2 u) (by positivity : 0 ≤ 2 * C2)
  have k4 := mul_le_mul_of_nonneg_left (S.γnΓ_le_cj2 u)
    (by positivity : 0 ≤ 4 * P.Ktr * (P.γN⁻¹ + P.γN))
  rw [eB]
  unfold Consts.KB
  rw [hC2] at k3 hJ
  linarith

/-! ### `lem:testbound`, first estimate -/

/-- **`lem:testbound`**, first estimate: `|||h L_h U|||_j² ≲ (1 + γ_N) |||U|||_j²`. -/
theorem tnj2_y_le {u : X} (hu : u ∈ S.Wh) : S.tnj2 (S.h • S.Lh u) ≤ P.Kty * S.tnj2 u := by
  have hh := S.h_pos; have hC := P.C_pos; have hcΔ := P.cΔ_pos; have hγ := P.hγN
  have hK1 := P.K1_pos; have hKtr := P.Ktr_pos; have hKJ := P.KJ_pos; have hKL := P.KL_pos
  have hKE := P.KE_pos
  set l := S.Lh u with hl
  have hlm : l ∈ S.Wh := S.Lh_mem hu
  have ht := S.tnj2_nonneg u
  have hLhE := S.LhE hu
  have hcj := S.cj2_le_tnj2 u
  have hQJ := (S.nQ_Jh_le_cj2 u).trans hcj
  -- (i) ghost penalty
  have i1 : S.h ^ 2 * S.Jh l ≤ P.KJ * S.tnj2 u := by
    have := S.LhJ' hu
    have := mul_le_mul_of_nonneg_left hQJ hKJ.le
    linarith
  -- (ii) `L²` term
  have i2 : S.h * S.nQ l ≤ (2 + 2 * P.KL) * S.tnj2 u := by
    have a1 := S.LhL2 hu
    have a2 : S.h * S.nQ (S.L u) ≤ S.tnj2 u := by
      have := S.cj2_nonneg u; rw [S.tnj2_eq]; linarith
    have a3 := mul_le_mul_of_nonneg_left hQJ (by positivity : 0 ≤ 2 * P.KL)
    linarith
  have i2' : S.h ^ 2 * S.nQ l ≤ (2 + 2 * P.KL) * S.tnj2 u := by
    have : S.h ^ 2 * S.nQ l ≤ S.h * S.nQ l := by
      have := S.nQ_nonneg l
      have h1 : S.h * (S.h * S.nQ l) ≤ 1 * (S.h * S.nQ l) :=
        mul_le_mul_of_nonneg_right S.h_le_one (by positivity)
      nlinarith
    linarith
  -- (iii) residual term
  have i3 : S.h ^ 2 * (S.h * S.nQ (S.L l)) ≤ P.C ^ 2 * (P.cΔ ^ 2 + 1) * P.KE * S.tnj2 u := by
    have slab : ∀ n, S.h ^ 2 * S.Q n (S.L l) (S.L l)
        ≤ P.C ^ 2 * (P.cΔ ^ 2 + 1) * S.E n l l := by
      intro n
      have hE := (S.E n).nonneg l
      have b1 := mul_le_mul_of_nonneg_left (S.L_le n l) (sq_nonneg S.h)
      have b2 : S.h ^ 2 * S.E n (S.dt l) (S.dt l) ≤ P.cΔ ^ 2 * (P.C * S.E n l l) := by
        calc S.h ^ 2 * S.E n (S.dt l) (S.dt l)
            ≤ P.cΔ ^ 2 * S.τ ^ 2 * S.E n (S.dt l) (S.dt l) :=
              mul_le_mul_of_nonneg_right S.h_sq_le ((S.E n).nonneg _)
          _ = P.cΔ ^ 2 * (S.τ ^ 2 * S.E n (S.dt l) (S.dt l)) := by ring
          _ ≤ P.cΔ ^ 2 * (P.C * S.E n l l) :=
              mul_le_mul_of_nonneg_left (S.inv_time n l hlm) (sq_nonneg _)
      have b3 := S.inv_space n l (S.Wd_le_Ws (S.Wh_le_Wd hlm))
      have b4 := mul_le_mul_of_nonneg_left (add_le_add b2 b3) hC.le
      nlinarith
    have s1 : S.h ^ 2 * S.nQ (S.L l) ≤ P.C ^ 2 * (P.cΔ ^ 2 + 1) * S.nE l := by
      unfold Setting.nQ Setting.nE; rw [mul_sum, mul_sum]
      exact sum_le_sum fun n _ => slab n
    have s2 := mul_le_mul_of_nonneg_left s1 hh.le
    have s3 := mul_le_mul_of_nonneg_left hLhE
      (by positivity : 0 ≤ P.C ^ 2 * (P.cΔ ^ 2 + 1))
    linarith
  -- (iv) jump terms
  have i4 : S.h ^ 2 * S.jn2 l ≤ 2 * P.K1 * P.cΔ * P.KE * S.tnj2 u := by
    have a1 := mul_le_mul_of_nonneg_left (S.jn2_le_traces l) (sq_nonneg S.h)
    have a2 := S.traces_Lh_le hu
    have a3 := mul_le_mul_of_nonneg_left hLhE (by positivity : 0 ≤ 2 * P.K1 * P.cΔ)
    linarith
  -- (v) boundary term
  have i5 : P.γN * (S.h ^ 2 * S.nΓ l)
      ≤ P.γN * P.Ktr * (2 + 2 * P.KL + P.KJ) * S.tnj2 u := by
    have a1 := mul_le_mul_of_nonneg_left
      ((S.nΓ_le_nbd l).trans (S.nbd_le hlm)) (sq_nonneg S.h)
    have e : S.h ^ 2 * (P.Ktr * S.h⁻¹ * (S.nQ l + S.h * S.Jh l))
        = P.Ktr * (S.h * S.nQ l + S.h ^ 2 * S.Jh l) := by field_simp
    rw [e] at a1
    have a2 := mul_le_mul_of_nonneg_left (add_le_add i2 i1) hKtr.le
    have a3 := mul_le_mul_of_nonneg_left (a1.trans a2) hγ.le
    linarith
  rw [S.tnj2_smul]
  unfold Consts.Kty
  have e : S.h ^ 2 * S.tnj2 l = S.h ^ 2 * (S.h * S.nQ (S.L l)) + S.h ^ 2 * S.nQ l
      + S.h ^ 2 * S.jn2 l + P.γN * (S.h ^ 2 * S.nΓ l) + S.h ^ 2 * S.Jh l := by
    unfold tnj2 tn2; ring
  rw [e]
  linarith

end Setting

end StWave
