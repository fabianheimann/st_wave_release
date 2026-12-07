import StWave.Stability

/-!
# Error analysis: `lem:cont`, `lem:consist`, `prop:strang`
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

namespace Setting

variable (S : Setting P X Bs Ts)

/-- `C_geo (1 + c_Δ)(1 + ‖w‖_{W^{1,∞}})`: `‖β_n‖_∞ ≤ Kg h` -/
def Kg : ℝ := P.C * (1 + P.cΔ) * (1 + S.wW)
/-- constants of `lem:cont` -/
noncomputable def Kc1 : ℝ := 3 + S.divInf + P.γN⁻¹ * P.C + S.Kg * P.C
noncomputable def Kc2 : ℝ := 4 + S.divInf + S.Kg * P.Ktr

theorem Kg_pos : 0 < S.Kg := by
  have := P.C_pos; have := P.cΔ_pos; have := S.wW_nonneg; unfold Kg; positivity
theorem Kc1_pos : 0 < S.Kc1 := by
  have := P.C_pos; have := S.Kg_pos; have := S.divInf_nonneg
  have : 0 < P.γN⁻¹ := inv_pos.2 P.hγN
  unfold Kc1; positivity
theorem Kc2_pos : 0 < S.Kc2 := by
  have := P.Ktr_pos; have := S.Kg_pos; have := S.divInf_nonneg
  unfold Kc2; positivity

/-! ### `lem:cont` (in Young form) -/

/-- the volume term `(U, LV)_{Q^h}` of `B_mc` -/
theorem cont_L (x v : X) {s : ℝ} (hs : 0 < s) :
    -(2 * ∑ n ∈ range S.N, S.Q n x (S.L v))
      ≤ s * (S.h⁻¹ * S.nQ x) + s⁻¹ * (S.h * S.nQ (S.L v)) := by
  have hh := S.h_pos; have hhi := S.hinv_pos
  have Y : -(s * S.h⁻¹ * S.nQ x + (s * S.h⁻¹)⁻¹ * S.nQ (S.L v))
      ≤ 2 * ∑ n ∈ range S.N, S.Q n x (S.L v) :=
    SemiIP.sum_young (range S.N) S.Q (fun _ => x) (fun _ => S.L v) (mul_pos hs hhi)
  have e : (s * S.h⁻¹)⁻¹ * S.nQ (S.L v) = s⁻¹ * (S.h * S.nQ (S.L v)) := by field_simp
  rw [e] at Y
  linarith

/-- the term `(div w U, V)_{Q^h}` of `B_mc` -/
theorem cont_div (x v : X) {s : ℝ} (hs : 0 < s) :
    -(2 * ∑ n ∈ range S.N, S.Qd n x v) ≤ S.divInf * (s * S.nQ x + s⁻¹ * S.nQ v) := by
  have Y : |2 * ∑ n ∈ range S.N, S.Qd n x v| ≤ S.divInf * (s * S.nQ x + s⁻¹ * S.nQ v) :=
    sum_young_of_sqrt (range S.N) (fun n => S.Qd n x v) (fun n => S.Q n x x)
      (fun n => S.Q n v v) S.divInf_nonneg (fun n => (S.Q n).nonneg x)
      (fun n => (S.Q n).nonneg v) hs (fun n => S.Qd_le n x v)
  exact (neg_le_abs _).trans Y

/-- the jump terms of `B_mc` -/
theorem cont_jump (x v : X) {s : ℝ} (hs : 0 < s) :
    -(2 * ∑ n ∈ range S.N, S.Om n (S.prev n x) (S.tjump n v))
        + 2 * S.Om S.N (S.prev S.N x) (S.prev S.N v)
      ≤ s * S.TT x + s⁻¹ * S.jn2 v := by
  have Y := SemiIP.sum_young (range S.N) S.Om (fun n => S.prev n x)
    (fun n => S.tjump n v) hs
  beta_reduce at Y
  have Y2 := (S.Om S.N).young_le hs (S.prev S.N x) (S.prev S.N v)
  have hp := S.sum_prev_eq x
  unfold jn2
  rw [← hp]
  linarith

/-- the boundary terms of `B_mc` -/
theorem cont_bd (x v : X) {s : ℝ} (hs : 0 < s) :
    2 * ∑ n ∈ range S.N, (S.Γ n (S.trn x) (S.trρ v) + P.γN * S.Γ n (S.trρ x) (S.trρ v))
      ≤ s * (P.γN⁻¹ * S.nbd x + P.γN * S.nΓ x) + s⁻¹ * (2 * (P.γN * S.nΓ v)) := by
  have hγ := P.hγN
  have hγi : 0 < P.γN⁻¹ := inv_pos.2 hγ
  have Y1 : 2 * ∑ n ∈ range S.N, S.Γ n (S.trn x) (S.trρ v)
      ≤ s * P.γN⁻¹ * ∑ n ∈ range S.N, S.Γ n (S.trn x) (S.trn x)
        + (s * P.γN⁻¹)⁻¹ * S.nΓ v :=
    SemiIP.sum_young_le (range S.N) S.Γ (fun _ => S.trn x) (fun _ => S.trρ v)
      (mul_pos hs hγi)
  have Y2 : 2 * ∑ n ∈ range S.N, S.Γ n (S.trρ x) (S.trρ v) ≤ s * S.nΓ x + s⁻¹ * S.nΓ v :=
    SemiIP.sum_young_le (range S.N) S.Γ (fun _ => S.trρ x) (fun _ => S.trρ v) hs
  have e : (s * P.γN⁻¹)⁻¹ = s⁻¹ * P.γN := by field_simp
  rw [e] at Y1
  have a1 : ∑ n ∈ range S.N, S.Γ n (S.trn x) (S.trn x) ≤ S.nbd x :=
    sum_le_sum fun n _ => S.trn_le n x
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ s * P.γN⁻¹)
  have a3 := mul_le_mul_of_nonneg_left Y2 hγ.le
  rw [sum_add_distrib, ← mul_sum]
  linarith

/-- the geometric mismatch, `lem:mismatch` -/
theorem cont_mis (x v : X) {s : ℝ} (hs : 0 < s) :
    2 * ∑ n ∈ range S.N, S.Mβ n x v
      ≤ S.Kg * S.h * (s * S.nbd x + s⁻¹ * S.nbd v) := by
  have hC := P.C_pos; have hh := S.h_pos; have hτ := S.τ_pos; have hw := S.wW_nonneg
  have Y : |2 * ∑ n ∈ range S.N, S.Mβ n x v|
      ≤ P.C * (S.h + S.τ) * (1 + S.wW) * (s * S.nbd x + s⁻¹ * S.nbd v) :=
    sum_young_of_sqrt (range S.N) (fun n => S.Mβ n x v) (fun n => S.bd n x x)
      (fun n => S.bd n v v) (by positivity) (fun n => (S.bd n).nonneg x)
      (fun n => (S.bd n).nonneg v) hs (fun n => S.mis_le n x v)
  have hκ : P.C * (S.h + S.τ) * (1 + S.wW) ≤ S.Kg * S.h := by
    have : S.h + S.τ ≤ (1 + P.cΔ) * S.h := by linarith [S.τ_le_h]
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ P.C * (1 + S.wW))
    unfold Kg; linarith
  have h0 : 0 ≤ s * S.nbd x + s⁻¹ * S.nbd v := by
    have := S.nbd_nonneg x; have := S.nbd_nonneg v
    have : 0 < s⁻¹ := inv_pos.2 hs
    positivity
  exact ((le_abs_self _).trans Y).trans (mul_le_mul_of_nonneg_right hκ h0)

/-- **`lem:cont`** in Young form: for all `U ∈ 𝓗¹_E`, `V ∈ W_h`, `s > 0`,
`2 B_h(U,V) ≤ s C₁ |||U|||_*² + s⁻¹ C₂ |||V|||_j²`
(equivalent to `B_h(U,V) ≤ (C₁C₂)^{1/2} |||U|||_* |||V|||_j`). -/
theorem continuity (x : X) {v : X} (hv : v ∈ S.Wh) {s : ℝ} (hs : 0 < s) :
    2 * S.Bh x v ≤ s * (S.Kc1 * S.tnstar2 x) + s⁻¹ * (S.Kc2 * S.tnj2 v) := by
  have hC := P.C_pos; have hγ := P.hγN; have hh := S.h_pos; have hhi := S.hinv_pos
  have hγi : 0 < P.γN⁻¹ := inv_pos.2 hγ
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hKg := S.Kg_pos; have hdiv := S.divInf_nonneg; have hKtr := P.Ktr_pos
  have c1 := S.cont_L x v hs
  have c2 := S.cont_div x v hs
  have c3 := S.cont_jump x v hs
  have c4 := S.cont_bd x v hs
  have c5 := S.cont_mis x v hs
  have hmc := S.Bh_eq_Bmc x v
  -- the `U` side
  have px1 := S.nQ_nonneg x; have px2 := S.nE_nonneg x; have px3 := S.gE_nonneg x
  have px4 := S.TT_nonneg x; have px5 := S.nΓ_nonneg x; have px6 := S.jn2_nonneg x
  have px7 := S.nQ_nonneg (S.L x); have px8 := S.nbd_nonneg x
  have q1 : 0 ≤ S.h⁻¹ * S.nE x := by positivity
  have q2 : 0 ≤ S.h * S.gE x := by positivity
  have q3 : 0 ≤ S.h * S.nQ (S.L x) := by positivity
  have q4 : 0 ≤ P.γN * S.nΓ x := by positivity
  have ht : S.tnstar2 x = S.h * S.nQ (S.L x) + S.nQ x + S.jn2 x + P.γN * S.nΓ x
      + S.h⁻¹ * S.nE x + S.h * S.gE x + S.TT x := rfl
  have x1 : S.h⁻¹ * S.nQ x ≤ S.tnstar2 x := by
    have := mul_le_mul_of_nonneg_left (S.nQ_le_nE x) hhi.le
    rw [ht]; linarith
  have x2 : S.nQ x ≤ S.tnstar2 x := by rw [ht]; linarith
  have x3 : S.TT x ≤ S.tnstar2 x := by rw [ht]; linarith
  have x4 : S.nbd x ≤ P.C * S.tnstar2 x := by
    have a1 := S.nbd_le_cont x
    have a2 : S.h⁻¹ * S.nE x + S.h * S.gE x ≤ S.tnstar2 x := by rw [ht]; linarith
    exact a1.trans (mul_le_mul_of_nonneg_left a2 hC.le)
  have x5 : P.γN * S.nΓ x ≤ S.tnstar2 x := by rw [ht]; linarith
  have x6 : S.h * S.nbd x ≤ P.C * S.tnstar2 x := by
    have : S.h * S.nbd x ≤ S.nbd x := mul_le_of_le_one_left px8 S.h_le_one
    linarith
  have hT := S.tnstar2_nonneg x
  have hx : S.h⁻¹ * S.nQ x + S.divInf * S.nQ x + S.TT x
      + (P.γN⁻¹ * S.nbd x + P.γN * S.nΓ x) + S.Kg * (S.h * S.nbd x)
      ≤ S.Kc1 * S.tnstar2 x := by
    have m1 := mul_le_mul_of_nonneg_left x2 hdiv
    have m2 := mul_le_mul_of_nonneg_left x4 hγi.le
    have m3 := mul_le_mul_of_nonneg_left x6 hKg.le
    unfold Kc1
    linarith
  -- the `V` side
  have pv1 := S.nQ_nonneg v; have pv2 := S.Jh_nonneg v; have pv3 := S.jn2_nonneg v
  have pv4 := S.nΓ_nonneg v; have pv5 := S.nQ_nonneg (S.L v)
  have r1 : 0 ≤ S.h * S.nQ (S.L v) := by positivity
  have r2 : 0 ≤ P.γN * S.nΓ v := by positivity
  have hv' : S.tnj2 v = S.h * S.nQ (S.L v) + S.nQ v + S.jn2 v + P.γN * S.nΓ v + S.Jh v :=
    rfl
  have v1 : S.h * S.nbd v ≤ P.Ktr * S.tnj2 v := by
    have a1 := mul_le_mul_of_nonneg_left (S.nbd_le hv) hh.le
    have e : S.h * (P.Ktr * S.h⁻¹ * (S.nQ v + S.h * S.Jh v))
        = P.Ktr * (S.nQ v + S.h * S.Jh v) := by field_simp
    rw [e] at a1
    have a2 : S.h * S.Jh v ≤ S.Jh v := mul_le_of_le_one_left pv2 S.h_le_one
    have a3 : S.nQ v + S.h * S.Jh v ≤ S.tnj2 v := by rw [hv']; linarith
    exact a1.trans (mul_le_mul_of_nonneg_left a3 hKtr.le)
  have hvv : S.h * S.nQ (S.L v) + S.divInf * S.nQ v + S.jn2 v + 2 * (P.γN * S.nΓ v)
      + S.Kg * (S.h * S.nbd v) ≤ S.Kc2 * S.tnj2 v := by
    have m1 : S.divInf * S.nQ v ≤ S.divInf * S.tnj2 v :=
      mul_le_mul_of_nonneg_left (by rw [hv']; linarith) hdiv
    have m2 := mul_le_mul_of_nonneg_left v1 hKg.le
    have : 0 ≤ S.tnj2 v := S.tnj2_nonneg v
    unfold Kc2
    rw [hv'] at m1 m2 ⊢
    nlinarith
  have X1 := mul_le_mul_of_nonneg_left hx hs.le
  have X2 := mul_le_mul_of_nonneg_left hvv hsi.le
  rw [hmc]
  unfold Bmc
  linarith

/-! ### `lem:consist` -/

/-- **`lem:consist`**, `eq:consist`: `B_h(U^e, V) = f_h(V) + E_D(V)`. -/
theorem consistency (hN : 0 < S.N) {ue Fe : X} {U0 : Ts} (ρD : Bs) (hpde : S.L ue = Fe)
    (hcont : ∀ n, S.bot (n + 1) ue = S.top n ue) (hinit : S.bot 0 ue = U0) (v : X) :
    S.Bh ue v = S.fh Fe U0 ρD v + S.ED (S.trρ ue - ρD) v := by
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hj : ∑ n ∈ range S.N, S.Om n (S.tjump n ue) (S.bot n v) = S.Om 0 U0 (S.bot 0 v) := by
    rw [hN', sum_range_succ']
    have h1 : ∀ n, S.tjump (n + 1) ue = 0 := by
      intro n
      simp only [tjump, prev, LinearMap.sub_apply, hcont n, sub_self]
    have h2 : S.tjump 0 ue = U0 := by
      simp [tjump, prev, hinit]
    simp only [h1, h2, map_zero, LinearMap.zero_apply, sum_const_zero, zero_add]
  unfold Bh Nb fh ED
  rw [hj, hpde]
  have e : ∑ n ∈ range S.N, (-S.Γ n (S.trρ ue) (S.trn v) + P.γN * S.Γ n (S.trρ ue) (S.trρ v))
      = ∑ n ∈ range S.N, (-S.Γ n ρD (S.trn v) + P.γN * S.Γ n ρD (S.trρ v))
        + ∑ n ∈ range S.N, (-S.Γ n (S.trρ ue - ρD) (S.trn v)
          + P.γN * S.Γ n (S.trρ ue - ρD) (S.trρ v)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [e]; ring

/-- **`lem:consist`**, `eq:ED` in Young form:
`2 |E_D(V)| ≤ s (h⁻¹ + γ_N) ‖δ‖² + s⁻¹ (C_tr + 1) |||V|||_j²`
(equivalent to `|E_D(V)| ≤ C_E (h^{-1/2} + γ_N^{1/2}) ‖δ‖ |||V|||_j`). -/
theorem ED_le (δ : Bs) {v : X} (hv : v ∈ S.Wh) {s : ℝ} (hs : 0 < s) :
    -(2 * S.ED δ v) ≤ s * ((S.h⁻¹ + P.γN) * S.nδ δ) + s⁻¹ * ((P.Ktr + 1) * S.tnj2 v) := by
  have hh := S.h_pos; have hhi := S.hinv_pos; have hγ := P.hγN
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  have hKtr := P.Ktr_pos
  have Y1 : 2 * ∑ n ∈ range S.N, S.Γ n δ (S.trn v)
      ≤ s * S.h⁻¹ * S.nδ δ + (s * S.h⁻¹)⁻¹ * ∑ n ∈ range S.N, S.Γ n (S.trn v) (S.trn v) :=
    SemiIP.sum_young_le (range S.N) S.Γ (fun _ => δ) (fun _ => S.trn v) (mul_pos hs hhi)
  have Y2 : -(s * S.nδ δ + s⁻¹ * S.nΓ v) ≤ 2 * ∑ n ∈ range S.N, S.Γ n δ (S.trρ v) :=
    SemiIP.sum_young (range S.N) S.Γ (fun _ => δ) (fun _ => S.trρ v) hs
  have e : (s * S.h⁻¹)⁻¹ = s⁻¹ * S.h := by field_simp
  rw [e] at Y1
  have a1 : ∑ n ∈ range S.N, S.Γ n (S.trn v) (S.trn v) ≤ S.nbd v :=
    sum_le_sum fun n _ => S.trn_le n v
  have pv1 := S.nQ_nonneg v; have pv2 := S.Jh_nonneg v; have pv3 := S.jn2_nonneg v
  have pv4 := S.nΓ_nonneg v; have pv5 := S.nQ_nonneg (S.L v)
  have r1 : 0 ≤ S.h * S.nQ (S.L v) := by positivity
  have r2 : 0 ≤ P.γN * S.nΓ v := by positivity
  have hv' : S.tnj2 v = S.h * S.nQ (S.L v) + S.nQ v + S.jn2 v + P.γN * S.nΓ v + S.Jh v :=
    rfl
  have v1 : S.h * S.nbd v ≤ P.Ktr * S.tnj2 v := by
    have b1 := mul_le_mul_of_nonneg_left (S.nbd_le hv) hh.le
    have e2 : S.h * (P.Ktr * S.h⁻¹ * (S.nQ v + S.h * S.Jh v))
        = P.Ktr * (S.nQ v + S.h * S.Jh v) := by field_simp
    rw [e2] at b1
    have b2 : S.h * S.Jh v ≤ S.Jh v := mul_le_of_le_one_left pv2 S.h_le_one
    have b3 : S.nQ v + S.h * S.Jh v ≤ S.tnj2 v := by rw [hv']; linarith
    exact b1.trans (mul_le_mul_of_nonneg_left b3 hKtr.le)
  have v2 : P.γN * S.nΓ v ≤ S.tnj2 v := by rw [hv']; linarith
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ s⁻¹ * S.h)
  have a3 := mul_le_mul_of_nonneg_left v1 hsi.le
  have a4 := mul_le_mul_of_nonneg_left v2 hsi.le
  have a5 := mul_le_mul_of_nonneg_left Y2 hγ.le
  have eD : S.ED δ v = -(∑ n ∈ range S.N, S.Γ n δ (S.trn v))
      + P.γN * ∑ n ∈ range S.N, S.Γ n δ (S.trρ v) := by
    unfold ED; rw [sum_add_distrib, sum_neg_distrib, mul_sum]
  rw [eD]
  linarith

/-! ### calculus for `|||·|||` -/

theorem tn2_sub_le (x y : X) : S.tn2 (x - y) ≤ 2 * S.tn2 x + 2 * S.tn2 y := by
  have e : x - y = x + (-1 : ℝ) • y := by simp [sub_eq_add_neg]
  have h := S.tn2_add_le x ((-1 : ℝ) • y)
  rw [← e, S.tn2_smul] at h
  linarith

end Setting

namespace ExpWeight

variable {S : Setting P X Bs Ts} {Wc : WConsts} (Ew : ExpWeight S Wc)

/-- Constant of `prop:strang` (squared). -/
noncomputable def Kst (S : Setting P X Bs Ts) (Wc : WConsts) : ℝ :=
  2 + 2 * (S.Kc2 + P.Ktr + 2) * Msq P Wc * ((cst P)⁻¹) ^ 2 * (S.Kc1 + 1)

theorem Kst_pos (S : Setting P X Bs Ts) (Wc : WConsts) : 0 < Kst S Wc := by
  have := S.Kc1_pos; have := S.Kc2_pos; have := P.Ktr_pos; have := Msq_pos P Wc
  have := cst_pos P
  unfold Kst; positivity

include Ew in
/-- **`prop:strang`** (squared):
`|||U^e - U_h|||² ≲ e^{2αT} (|||U^e - W_h|||_*² + ‖W_h‖_J² + (h⁻¹ + γ_N) ‖ρ^e - ρ_D^h‖²_∂)`
for every `W_h ∈ W_h`. -/
theorem strang (hS : Small S Wc) (D : ErrorData S) {wh : X} (hwh : wh ∈ S.Wh) :
    S.tn2 (D.ue - D.uh)
      ≤ Kst S Wc * (Wc.c0⁻¹) ^ 2 * (S.tnstar2 (D.ue - wh) + S.Jh wh
          + (S.h⁻¹ + P.γN) * S.nδ (S.trρ D.ue - D.ρD)) := by
  have hM := Msq_pos P Wc; have hK1 := S.Kc1_pos; have hK2 := S.Kc2_pos
  have hKtr := P.Ktr_pos; have hcst := cst_pos P; have hc0 := Wc.hc0
  have hi1 := Ew.toWeight.one_le_c0inv
  have hγ := P.hγN; have hhi := S.hinv_pos
  set δ := S.trρ D.ue - D.ρD with hδ
  set e : X := D.uh - wh with he
  have heW : e ∈ S.Wh := S.Wh.sub_mem D.uh_mem hwh
  obtain ⟨v, hv, hv1, hv2⟩ := Ew.inf_sup hS heW
  set T : ℝ := S.tnstar2 (D.ue - wh) with hT
  have hT0 : 0 ≤ T := S.tnstar2_nonneg _
  have hJ0 := S.Jh_nonneg wh
  have hδ0 : 0 ≤ S.nδ δ := sum_nonneg fun n _ => (S.Γ n).nonneg _
  have hte := S.tnj2_nonneg e; have htv := S.tnj2_nonneg v
  -- error equation
  have hcons := S.consistency D.N_pos D.ρD D.pde D.cont D.init v
  have herr : S.BJ e v = S.Bh (D.ue - wh) v - S.Jb wh v - S.ED δ v := by
    rw [he, S.BJ_sub_left, S.Bh_sub_left, D.disc v hv, hcons]
    unfold Setting.BJ; ring
  -- Young with `s = K₃ M² / (c' e^{-αT})`
  set a := cst P * Wc.c0 with ha
  have ha0 : 0 < a := by positivity
  set K3 := S.Kc2 + P.Ktr + 2 with hK3
  have hK30 : 0 < K3 := by positivity
  have hs0 : 0 < K3 * Msq P Wc * a⁻¹ := by positivity
  set s := K3 * Msq P Wc * a⁻¹ with hs_def
  have hsi : 0 < s⁻¹ := inv_pos.2 hs0
  have c1 := S.continuity (D.ue - wh) hv hs0
  have c2 : -(s * S.Jh wh + s⁻¹ * S.Jh v) ≤ 2 * S.Jb wh v :=
    SemiIP.sum_young (range S.N) S.j (fun _ => wh) (fun _ => v) hs0
  have c3 := S.ED_le δ hv hs0
  have hJv : S.Jh v ≤ S.tnj2 v := by
    have := S.tn2_nonneg v; unfold Setting.tnj2; linarith
  set R := S.Kc1 * T + S.Jh wh + (S.h⁻¹ + P.γN) * S.nδ δ with hR
  have c4 : 2 * S.BJ e v ≤ s * R + s⁻¹ * (K3 * S.tnj2 v) := by
    have := mul_le_mul_of_nonneg_left hJv hsi.le
    rw [herr, hR, hK3]
    linarith
  have c5 : s⁻¹ * (K3 * S.tnj2 v) ≤ a * S.tnj2 e := by
    have := mul_le_mul_of_nonneg_left hv1 (by positivity : 0 ≤ s⁻¹ * K3)
    have e2 : s⁻¹ * K3 * (Msq P Wc * S.tnj2 e) = a * S.tnj2 e := by
      rw [hs_def]; field_simp
    linarith
  have hR0 : 0 ≤ R := by positivity
  -- `|||E_h|||_j² ≤ K₃ M² a⁻² R`
  have hE : S.tnj2 e ≤ K3 * Msq P Wc * a⁻¹ ^ 2 * R := by
    have h1 : a * S.tnj2 e ≤ s * R := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.2 ha0).le
    have e3 : a⁻¹ * (a * S.tnj2 e) = S.tnj2 e := by field_simp
    rw [e3] at h2
    calc S.tnj2 e ≤ a⁻¹ * (s * R) := h2
      _ = K3 * Msq P Wc * a⁻¹ ^ 2 * R := by rw [hs_def]; ring
  -- triangle inequality
  have hsplit : D.ue - D.uh = (D.ue - wh) - e := by rw [he]; abel
  have h1 := S.tn2_sub_le (D.ue - wh) e
  rw [← hsplit] at h1
  have h2 := S.tn2_le_tnstar2 (D.ue - wh)
  have h3 := S.tn2_le_tnj2 e
  set R0 := T + S.Jh wh + (S.h⁻¹ + P.γN) * S.nδ δ with hR0'
  have hR00 : 0 ≤ R0 := by positivity
  have hRR : R ≤ (S.Kc1 + 1) * R0 := by
    have : 0 ≤ S.Kc1 * (S.Jh wh + (S.h⁻¹ + P.γN) * S.nδ δ) := by positivity
    rw [hR, hR0']; linarith
  have hainv : a⁻¹ ^ 2 = (cst P)⁻¹ ^ 2 * Wc.c0⁻¹ ^ 2 := by rw [ha, mul_inv, mul_pow]
  have hi2 : 1 ≤ Wc.c0⁻¹ ^ 2 := one_le_pow₀ hi1
  have h4 : S.tnj2 e ≤ K3 * Msq P Wc * (cst P)⁻¹ ^ 2 * (S.Kc1 + 1) * (Wc.c0⁻¹ ^ 2 * R0) := by
    have := mul_le_mul_of_nonneg_left hRR (by positivity : 0 ≤ K3 * Msq P Wc * a⁻¹ ^ 2)
    rw [hainv] at this hE
    linarith
  have h5 : T ≤ Wc.c0⁻¹ ^ 2 * R0 := by
    have : R0 ≤ Wc.c0⁻¹ ^ 2 * R0 := le_mul_of_one_le_left hR00 hi2
    have : T ≤ R0 := by
      have : 0 ≤ (S.h⁻¹ + P.γN) * S.nδ δ := by positivity
      rw [hR0']; linarith
    linarith
  unfold Kst
  rw [← hK3]
  linarith

end ExpWeight

end StWave
