import Mathlib

/-!
# Symmetric positive semidefinite bilinear forms

All `L²`-type inner products of the paper (over `Q^n`, over the active prisms, over facets,
over time levels, the Ghost penalty form `j_h^n`) are modelled as symmetric positive
semidefinite bilinear forms on abstract real vector spaces. Cauchy–Schwarz / Young
inequalities then need no assumption.
-/

namespace StWave

/-- A symmetric positive semidefinite bilinear form. -/
structure SemiIP (Y : Type*) [AddCommGroup Y] [Module ℝ Y] where
  B : Y →ₗ[ℝ] Y →ₗ[ℝ] ℝ
  symm : ∀ a b, B a b = B b a
  nonneg : ∀ a, 0 ≤ B a a

namespace SemiIP

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (b : SemiIP Y)

instance : CoeFun (SemiIP Y) (fun _ => Y → Y →ₗ[ℝ] ℝ) := ⟨fun b => b.B⟩

/-- Young's inequality `2 |b(x,y)| ≤ s b(x,x) + s⁻¹ b(y,y)`. -/
theorem young {s : ℝ} (hs : 0 < s) (x y : Y) :
    |2 * b x y| ≤ s * b x x + s⁻¹ * b y y := by
  have h1 := b.nonneg (s • x - y)
  have h2 := b.nonneg (s • x + y)
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at h1 h2
  rw [b.symm y x] at h1 h2
  have h1' : 0 ≤ s * (s * b x x - 2 * b x y) + b y y := by linarith
  have h2' : 0 ≤ s * (s * b x x + 2 * b x y) + b y y := by linarith
  have e1 : s⁻¹ * (s * (s * b x x - 2 * b x y) + b y y)
      = s * b x x - 2 * b x y + s⁻¹ * b y y := by field_simp
  have e2 : s⁻¹ * (s * (s * b x x + 2 * b x y) + b y y)
      = s * b x x + 2 * b x y + s⁻¹ * b y y := by field_simp
  have g1 := mul_nonneg (inv_nonneg.2 hs.le) h1'
  have g2 := mul_nonneg (inv_nonneg.2 hs.le) h2'
  rw [e1] at g1
  rw [e2] at g2
  rw [abs_le]
  constructor <;> linarith

theorem young_le {s : ℝ} (hs : 0 < s) (x y : Y) :
    2 * b x y ≤ s * b x x + s⁻¹ * b y y :=
  (le_abs_self _).trans (b.young hs x y)

theorem young_ge {s : ℝ} (hs : 0 < s) (x y : Y) :
    -(s * b x x + s⁻¹ * b y y) ≤ 2 * b x y :=
  (abs_le.1 (b.young hs x y)).1

theorem add_sq_le (x y : Y) : b (x + y) (x + y) ≤ 2 * b x x + 2 * b y y := by
  have h := b.nonneg (x - y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h ⊢
  rw [b.symm y x] at h ⊢
  linarith

theorem sub_sq_le (x y : Y) : b (x - y) (x - y) ≤ 2 * b x x + 2 * b y y := by
  have h := b.nonneg (x + y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h ⊢
  rw [b.symm y x] at h ⊢
  linarith

theorem add_sq_le_map {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (f : Z →ₗ[ℝ] Y) (x y : Z) :
    b (f (x + y)) (f (x + y)) ≤ 2 * b (f x) (f x) + 2 * b (f y) (f y) := by
  have := b.add_sq_le (f x) (f y)
  rwa [← map_add] at this

theorem smul_sq (c : ℝ) (x : Y) : b (c • x) (c • x) = c ^ 2 * b x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Lower bound for `b(a + m, a - d)` (used for the term `(C)` in `lemma_derivative_testing`). -/
theorem cross_lower (a m d : Y) :
    3 / 4 * b a a - 5 / 2 * b m m - 5 / 2 * b d d ≤ b (a + m) (a - d) := by
  have y1 := b.young_le (by norm_num : (0 : ℝ) < 1 / 4) a d
  have y2 := b.young_ge (by norm_num : (0 : ℝ) < 4) m a
  have y3 := b.young_le one_pos m d
  simp only [map_add, map_sub, LinearMap.add_apply]
  norm_num at y1 y2 y3
  linarith

/-- Young's inequality for sums of inner products. -/
theorem sum_young {κ : Type*} (t : Finset κ) (b : κ → SemiIP Y) (x y : κ → Y) {s : ℝ}
    (hs : 0 < s) :
    -(s * ∑ k ∈ t, b k (x k) (x k) + s⁻¹ * ∑ k ∈ t, b k (y k) (y k))
      ≤ 2 * ∑ k ∈ t, b k (x k) (y k) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun k _ => (b k).young_ge hs _ _

/-- Young's inequality for sums of inner products, upper bound. -/
theorem sum_young_le {κ : Type*} (t : Finset κ) (b : κ → SemiIP Y) (x y : κ → Y) {s : ℝ}
    (hs : 0 < s) :
    2 * ∑ k ∈ t, b k (x k) (y k)
      ≤ s * ∑ k ∈ t, b k (x k) (x k) + s⁻¹ * ∑ k ∈ t, b k (y k) (y k) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (b k).young_le hs _ _

end SemiIP

/-- `2 √x √y ≤ s x + s⁻¹ y`. -/
theorem two_sqrt_mul_sqrt_le {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
    2 * (√x * √y) ≤ s * x + s⁻¹ * y := by
  have h := mul_nonneg (inv_nonneg.2 hs.le) (sq_nonneg (s * √x - √y))
  have e : s⁻¹ * (s * √x - √y) ^ 2 = s * (√x) ^ 2 - 2 * (√x * √y) + s⁻¹ * (√y) ^ 2 := by
    field_simp
    ring
  rw [e, Real.sq_sqrt hx, Real.sq_sqrt hy] at h
  linarith

/-- From a Cauchy–Schwarz type bound to Young's inequality. -/
theorem young_of_sqrt {a κ x y s : ℝ} (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s)
    (h : |a| ≤ κ * √x * √y) : |2 * a| ≤ κ * (s * x + s⁻¹ * y) := by
  rw [abs_mul, abs_two]
  have h1 := mul_le_mul_of_nonneg_left (two_sqrt_mul_sqrt_le hx hy hs) hκ
  linarith

/-- Summed version of `young_of_sqrt`. -/
theorem sum_young_of_sqrt (t : Finset ℕ) (a x y : ℕ → ℝ) {κ s : ℝ} (hκ : 0 ≤ κ)
    (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) (hs : 0 < s)
    (h : ∀ n, |a n| ≤ κ * √(x n) * √(y n)) :
    |2 * ∑ n ∈ t, a n| ≤ κ * (s * ∑ n ∈ t, x n + s⁻¹ * ∑ n ∈ t, y n) := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => young_of_sqrt hκ (hx n) (hy n) hs (h n)

/-- Summation of a slab-wise estimate. -/
theorem sum_le_mul_sum {s : Finset ℕ} {a b : ℕ → ℝ} {K : ℝ} (h : ∀ n, a n ≤ K * b n) :
    ∑ n ∈ s, a n ≤ K * ∑ n ∈ s, b n := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => h n

end StWave
