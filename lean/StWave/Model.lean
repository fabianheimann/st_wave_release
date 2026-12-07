import StWave.Apriori

/-!
# Sanity check: the assumptions are not contradictory

A trivial model (one time slab, all operators and inner products zero) of `Setting`,
`ExpWeight`, `Small` and `ErrorData`. This only shows that the list of assumptions in
`Setting.lean` is consistent; it says nothing about whether the assumptions hold for the
actual method (that would require formalising meshes, cut cells and polynomial spaces).
-/

namespace StWave

/-- The zero form. -/
def SemiIP.zero (Y : Type*) [AddCommGroup Y] [Module ℝ Y] : SemiIP Y where
  B := 0
  symm := by simp
  nonneg := by simp

/-- A trivial model of the setting with mesh size `h = Δt = h₀`. -/
noncomputable def trivialSetting (P : Consts) (h₀ : ℝ) (h0 : 0 < h₀) (h1 : h₀ ≤ 1) :
    Setting P ℝ ℝ ℝ where
  N := 1
  h := h₀
  τ := h₀
  divInf := 0
  wW := 0
  h_pos := h0
  τ_pos := h0
  h_le_one := h1
  τ_le_one := h1
  h_le_τ := le_mul_of_one_le_left h0.le P.hcΔ
  τ_le_h := le_mul_of_one_le_left h0.le P.hcΔ
  divInf_nonneg := le_refl _
  wW_nonneg := le_refl _
  Wh := ⊤
  Wd := ⊤
  Ws := ⊤
  Wh_le_Wd := le_refl _
  Wd_le_Ws := le_refl _
  L := 0
  dt := 0
  Wop := 0
  Rw := 0
  Osw := 0
  L_eq := by simp
  trρ := 0
  trn := 0
  bot := fun _ => 0
  top := fun _ => 0
  dt_mem := fun _ _ => trivial
  Wop_mem := fun _ _ => trivial
  Osw_mem := fun _ _ => trivial
  Q := fun _ => SemiIP.zero ℝ
  E := fun _ => SemiIP.zero ℝ
  Eg := fun _ => SemiIP.zero ℝ
  j := fun _ => SemiIP.zero ℝ
  jg := fun _ => SemiIP.zero ℝ
  bd := fun _ => SemiIP.zero ℝ
  Γ := fun _ => SemiIP.zero ℝ
  Om := fun _ => SemiIP.zero ℝ
  Qd := fun _ => 0
  Mβ := fun _ => 0
  Q_le_E := by simp [SemiIP.zero]
  trρ_le := by simp [SemiIP.zero]
  trn_le := by simp [SemiIP.zero]
  Qd_le := by simp [SemiIP.zero]
  ibp := by simp [SemiIP.zero]
  mis_le := by simp [SemiIP.zero]
  trace_time := by simp [SemiIP.zero]
  trace1 := by simp [SemiIP.zero]
  inv_time := by simp [SemiIP.zero]
  inv_space := by simp [SemiIP.zero]
  L_le := by simp [SemiIP.zero]
  Rw_le := by simp [SemiIP.zero]
  gp1 := by simp [SemiIP.zero]
  gp4_t := by simp [SemiIP.zero]
  gp4_x := by simp [SemiIP.zero]
  patch := by simp [SemiIP.zero]
  osw := by simp [SemiIP.zero]
  coef := by simp [SemiIP.zero]

/-- A trivial model of the exponential weight and the temporal projection. -/
noncomputable def trivialExpWeight (P : Consts) (h₀ : ℝ) (h0 : 0 < h₀) (h1 : h₀ ≤ 1)
    (Wc : WConsts) (hc1 : Wc.c0 ≤ 1) : ExpWeight (trivialSetting P h₀ h0 h1) Wc where
  H := 0
  Hb := 0
  lo := fun _ => 1
  hi := fun _ => 1
  phi := fun _ => 1
  c0_le_lo := fun _ => hc1
  lo_le_hi := fun _ => le_refl _
  hi_le := fun _ => by have := Wc.hCφ; linarith
  hi_le_one := fun _ => le_refl _
  c0_le_phi := fun _ => hc1
  phi_le_one := fun _ => le_refl _
  H_mem := fun _ _ => trivial
  trρ_H := by simp [trivialSetting]
  trn_H := by simp [trivialSetting]
  bot_M := by simp [trivialSetting]
  top_M := by simp [trivialSetting]
  L_M := by simp [trivialSetting]
  Q_symm := by simp [trivialSetting, SemiIP.zero]
  j_symm := by simp [trivialSetting, SemiIP.zero]
  Γ_symm := by simp [trivialSetting, SemiIP.zero]
  Qd_symm := by simp [trivialSetting]
  Mβ_symm := by simp [trivialSetting]
  Q_lo := by simp [trivialSetting, SemiIP.zero]
  j_lo := by simp [trivialSetting, SemiIP.zero]
  Γ_lo := by simp [trivialSetting, SemiIP.zero]
  Q_hi := by simp [trivialSetting, SemiIP.zero]
  E_hi := by simp [trivialSetting, SemiIP.zero]
  j_hi := by simp [trivialSetting, SemiIP.zero]
  Γ_hi := by simp [trivialSetting, SemiIP.zero]
  Pw := 0
  Pw_mem := fun _ _ => trivial
  r_mem := fun _ _ => trivial
  superapprox := by simp [trivialSetting, SemiIP.zero]
  superapprox_dt := by simp [trivialSetting, SemiIP.zero]

/-- A trivial model of the data of the error analysis. -/
noncomputable def trivialErrorData (P : Consts) (h₀ : ℝ) (h0 : 0 < h₀) (h1 : h₀ ≤ 1) :
    ErrorData (trivialSetting P h₀ h0 h1) where
  ue := 0
  uh := 0
  Ih := 0
  Fe := 0
  U0 := 0
  ρD := 0
  N_pos := Nat.one_pos
  uh_mem := trivial
  Ih_mem := trivial
  pde := by simp
  cont := by simp [trivialSetting]
  init := by simp [trivialSetting]
  disc := by simp [Setting.BJ, Setting.Bh, Setting.Nb, Setting.Jb, Setting.fh]
  ks := 1
  kt := 1
  m := 1
  Ci := 0
  CD := 0
  Usq := 0
  hCi := le_refl _
  hUsq := le_refl _
  datum := by simp [Setting.nδ, trivialSetting, SemiIP.zero]
  i_L2 := by simp [Setting.nE, trivialSetting, SemiIP.zero]
  i_dt := by simp [Setting.nE, trivialSetting, SemiIP.zero]
  i_grad := by simp [Setting.gE, trivialSetting, SemiIP.zero]
  i_time := by simp [trivialSetting, SemiIP.zero]
  i_J := by simp [Setting.Jh, trivialSetting, SemiIP.zero]

/-- The hypotheses of the main theorems (`Setting`, `ExpWeight`, `Small`, `ErrorData`) can be
satisfied simultaneously: for every choice of the constants there are `α`, `h₀` and a model. -/
theorem assumptions_consistent (P : Consts) :
    ∃ (Wc : WConsts) (S : Setting P ℝ ℝ ℝ) (_ : ExpWeight S Wc) (_ : ErrorData S),
      ExpWeight.Small S Wc := by
  -- `α` as in `lem:symtest2` for `|div w|_∞ = 0`, `‖w‖_{W^{1,∞}} = 0`
  let α₀ : ℝ := P.C * (1 + P.cΔ) * (1 + 0) * (P.Ktr * 1) + 2
  let Wc : WConsts := ⟨α₀, 1, 1, 1, one_pos, le_refl _, le_refl _⟩
  let S₁ := trivialSetting P 1 one_pos (le_refl _)
  let K : ℝ := ExpWeight.Ka P Wc + ExpWeight.Kb S₁ Wc + ExpWeight.Ksup P
  have hK : 0 < K := by
    have := ExpWeight.Ka_pos P Wc; have := ExpWeight.Kb_pos S₁ Wc
    have := ExpWeight.Ksup_pos P
    positivity
  let h₀ : ℝ := min 1 (1 / (64 * K ^ 2))
  have h0 : 0 < h₀ := lt_min one_pos (by positivity)
  have h1 : h₀ ≤ 1 := min_le_left _ _
  let S := trivialSetting P h₀ h0 h1
  let Ew := trivialExpWeight P h₀ h0 h1 Wc (le_refl _)
  refine ⟨Wc, S, Ew, trivialErrorData P h₀ h0 h1, ?_⟩
  refine Ew.small_of_h_le ?_ ?_
  · show (0 : ℝ) + P.C * (1 + P.cΔ) * (1 + 0) * (P.Ktr * 1) + 2 ≤ α₀
    simp [α₀]
  · have e : ExpWeight.Kb S Wc = ExpWeight.Kb S₁ Wc := rfl
    show h₀ ≤ (1 : ℝ) ^ 2 / (64 * (ExpWeight.Ka P Wc + ExpWeight.Kb S Wc + ExpWeight.Ksup P) ^ 2)
    rw [e, one_pow]
    exact min_le_right _ _

end StWave
