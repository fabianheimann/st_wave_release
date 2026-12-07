import Mathlib

/-!
# The Gronwall step of `lem:energy`

`lem:energy` derives from the energy identity `eq:energy`,
`½ d/dt ‖U‖² = (F,U) + ½ (div w U, U)`, the bound
`‖U(T)‖ ≤ e^{|div w|_∞ T/2} (‖U_0‖ + ∫_0^T ‖F‖ dt)`.

Here `E t = ‖U(t)‖²_{Ω(t)}`, `f t = ‖F(t)‖_{Ω(t)}`, `d = |div w|_∞`, and the hypothesis
`hineq` is `eq:energy` after Cauchy–Schwarz. The proof is the regularisation argument
sketched in the paper: `y_ε = (E + ε²)^{1/2}` is differentiable with
`y_ε' ≤ f + (d/2) y_ε`, hence `e^{-dt/2} y_ε - ∫_0^t e^{-ds/2} f` is nonincreasing; then
`ε → 0`. No division by `‖U‖` and no assumption `‖U(t)‖ ≠ 0` is needed.
-/

namespace StWave

open Real MeasureTheory

theorem energy_bound {E E' f : ℝ → ℝ} {d T : ℝ} (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hE0 : ∀ t, 0 ≤ E t) (hf0 : ∀ t, 0 ≤ f t) (hf : Continuous f)
    (hE : ∀ t, HasDerivAt E (E' t) t)
    (hineq : ∀ t, E' t ≤ 2 * f t * √(E t) + d * E t) :
    √(E T) ≤ exp (d * T / 2) * (√(E 0) + ∫ t in (0 : ℝ)..T, f t) := by
  -- the weighted source term
  set g : ℝ → ℝ := fun s => exp (-(d * s / 2)) * f s with hg
  have hgc : Continuous g := by rw [hg]; fun_prop
  have hGd : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, g s) (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hGT : ∫ s in (0 : ℝ)..T, g s ≤ ∫ s in (0 : ℝ)..T, f s := by
    refine intervalIntegral.integral_mono_on hT (hgc.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) fun s hs => ?_
    have h1 : exp (-(d * s / 2)) ≤ 1 := by
      rw [exp_le_one_iff]
      have : 0 ≤ d * s := mul_nonneg hd hs.1
      linarith
    calc g s = exp (-(d * s / 2)) * f s := rfl
      _ ≤ 1 * f s := mul_le_mul_of_nonneg_right h1 (hf0 s)
      _ = f s := one_mul _
  -- the regularised estimate
  have key : ∀ ε : ℝ, 0 < ε →
      √(E T) ≤ exp (d * T / 2) * (√(E 0) + ∫ t in (0 : ℝ)..T, f t) + exp (d * T / 2) * ε := by
    intro ε hε
    set y : ℝ → ℝ := fun t => √(E t + ε ^ 2) with hy
    have hpos : ∀ t, 0 < E t + ε ^ 2 := fun t => by have := hE0 t; positivity
    have hy0 : ∀ t, 0 < y t := fun t => Real.sqrt_pos.2 (hpos t)
    have hysq : ∀ t, y t * y t = E t + ε ^ 2 := fun t => Real.mul_self_sqrt (hpos t).le
    have hyd : ∀ t, HasDerivAt y (E' t / (2 * y t)) t := fun t =>
      ((hE t).add_const (ε ^ 2)).sqrt (hpos t).ne'
    -- `y' ≤ f + (d/2) y`
    have hy' : ∀ t, E' t / (2 * y t) ≤ f t + d / 2 * y t := by
      intro t
      have h2y : 0 < 2 * y t := by have := hy0 t; positivity
      rw [div_le_iff₀ h2y]
      have h1 : √(E t) ≤ y t := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      have h2 : E t ≤ y t * y t := by rw [hysq]; nlinarith [sq_nonneg ε]
      have h3 := hineq t
      have h4 := mul_le_mul_of_nonneg_left h1 (by have := hf0 t; positivity : 0 ≤ 2 * f t)
      have h5 := mul_le_mul_of_nonneg_left h2 hd
      nlinarith
    -- `z = e^{-dt/2} y - ∫_0^t e^{-ds/2} f` is nonincreasing
    set z : ℝ → ℝ := fun t => exp (-(d * t / 2)) * y t - ∫ s in (0 : ℝ)..t, g s with hz
    have hzd : ∀ t, HasDerivAt z
        (exp (-(d * t / 2)) * (-(d / 2)) * y t + exp (-(d * t / 2)) * (E' t / (2 * y t))
          - g t) t := by
      intro t
      have he : HasDerivAt (fun t : ℝ => exp (-(d * t / 2)))
          (exp (-(d * t / 2)) * (-(d / 2))) t := by
        have h0 : HasDerivAt (fun t : ℝ => -(d * t / 2)) (-(d / 2)) t := by
          have h00 : HasDerivAt (fun t : ℝ => (-(d / 2)) * t) (-(d / 2)) t := by
            simpa using (hasDerivAt_id t).const_mul (-(d / 2))
          have e : (fun t : ℝ => -(d * t / 2)) = fun t : ℝ => (-(d / 2)) * t := by
            funext x; ring
          rw [e]; exact h00
        exact h0.exp
      exact (he.mul (hyd t)).sub (hGd t)
    have hzanti : Antitone z := by
      refine antitone_of_deriv_nonpos (fun t => (hzd t).differentiableAt) fun t => ?_
      rw [(hzd t).deriv]
      have hexp : 0 < exp (-(d * t / 2)) := exp_pos _
      have h1 := mul_le_mul_of_nonneg_left (hy' t) hexp.le
      have hgt : g t = exp (-(d * t / 2)) * f t := rfl
      rw [hgt]
      nlinarith
    have hzT := hzanti hT
    simp only [hz, intervalIntegral.integral_same, mul_zero, zero_div, neg_zero, exp_zero,
      one_mul, sub_zero] at hzT
    -- back to `√E`
    have hyT : √(E T) ≤ y T := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    have hy00 : y 0 ≤ √(E 0) + ε := by
      have h1 : √(E 0 + ε ^ 2) ≤ √((√(E 0) + ε) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have := Real.sq_sqrt (hE0 0)
        have := Real.sqrt_nonneg (E 0)
        nlinarith
      rwa [Real.sqrt_sq (by have := Real.sqrt_nonneg (E 0); positivity)] at h1
    have hexpT : 0 < exp (d * T / 2) := exp_pos _
    have hee : exp (d * T / 2) * exp (-(d * T / 2)) = 1 := by
      rw [← exp_add]; simp
    have h6 : exp (-(d * T / 2)) * y T ≤ √(E 0) + ε + ∫ s in (0 : ℝ)..T, f s := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 hexpT.le
    have h8 : exp (d * T / 2) * (exp (-(d * T / 2)) * y T) = y T := by
      rw [← mul_assoc, hee, one_mul]
    rw [h8] at h7
    calc √(E T) ≤ y T := hyT
      _ ≤ exp (d * T / 2) * (√(E 0) + ε + ∫ s in (0 : ℝ)..T, f s) := h7
      _ = exp (d * T / 2) * (√(E 0) + ∫ t in (0 : ℝ)..T, f t) + exp (d * T / 2) * ε := by ring
  -- `ε → 0`
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hexpT : 0 < exp (d * T / 2) := exp_pos _
  have := key (δ / exp (d * T / 2)) (by positivity)
  have e : exp (d * T / 2) * (δ / exp (d * T / 2)) = δ := by field_simp
  rw [e] at this
  exact this

end StWave
