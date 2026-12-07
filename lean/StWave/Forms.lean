import StWave.Lemmas

/-!
# Bilinearity of `B_h`, `J`, and the mass conserving form (`lem:mismatch`)
-/

namespace StWave

open Finset Real

variable {P : Consts} {X Bs Ts : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Bs] [Module ℝ Bs] [AddCommGroup Ts] [Module ℝ Ts]

namespace Setting

variable (S : Setting P X Bs Ts)

/-! ### linearity -/

theorem Bh_add_right (u v v' : X) : S.Bh u (v + v') = S.Bh u v + S.Bh u v' := by
  unfold Bh Nb
  simp only [map_add, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_; ring
theorem Bh_smul_right (c : ℝ) (u v : X) : S.Bh u (c • v) = c * S.Bh u v := by
  unfold Bh Nb
  simp only [map_smul, smul_eq_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_; ring
theorem Bh_add_left (u u' v : X) : S.Bh (u + u') v = S.Bh u v + S.Bh u' v := by
  unfold Bh Nb
  simp only [map_add, LinearMap.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_; ring
theorem Bh_smul_left (c : ℝ) (u v : X) : S.Bh (c • u) v = c * S.Bh u v := by
  unfold Bh Nb
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_; ring
theorem Jb_add_right (u v v' : X) : S.Jb u (v + v') = S.Jb u v + S.Jb u v' := by
  unfold Jb; simp only [map_add, sum_add_distrib]
theorem Jb_smul_right (c : ℝ) (u v : X) : S.Jb u (c • v) = c * S.Jb u v := by
  unfold Jb; simp only [map_smul, smul_eq_mul, mul_sum]
theorem Jb_add_left (u u' v : X) : S.Jb (u + u') v = S.Jb u v + S.Jb u' v := by
  unfold Jb; simp only [map_add, LinearMap.add_apply, sum_add_distrib]
theorem Jb_smul_left (c : ℝ) (u v : X) : S.Jb (c • u) v = c * S.Jb u v := by
  unfold Jb; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
theorem BJ_add_right (u v v' : X) : S.BJ u (v + v') = S.BJ u v + S.BJ u v' := by
  unfold BJ; rw [Bh_add_right, Jb_add_right]; ring
theorem BJ_smul_right (c : ℝ) (u v : X) : S.BJ u (c • v) = c * S.BJ u v := by
  unfold BJ; rw [Bh_smul_right, Jb_smul_right]; ring
theorem BJ_add_left (u u' v : X) : S.BJ (u + u') v = S.BJ u v + S.BJ u' v := by
  unfold BJ; rw [Bh_add_left, Jb_add_left]; ring
theorem BJ_smul_left (c : ℝ) (u v : X) : S.BJ (c • u) v = c * S.BJ u v := by
  unfold BJ; rw [Bh_smul_left, Jb_smul_left]; ring

theorem Bh_sub_right (u v v' : X) : S.Bh u (v - v') = S.Bh u v - S.Bh u v' := by
  have e : v - v' = v + (-1 : ℝ) • v' := by simp [sub_eq_add_neg]
  rw [e, Bh_add_right, Bh_smul_right]; ring
theorem Jb_sub_right (u v v' : X) : S.Jb u (v - v') = S.Jb u v - S.Jb u v' := by
  have e : v - v' = v + (-1 : ℝ) • v' := by simp [sub_eq_add_neg]
  rw [e, Jb_add_right, Jb_smul_right]; ring
theorem Bh_sub_left (u u' v : X) : S.Bh (u - u') v = S.Bh u v - S.Bh u' v := by
  have e : u - u' = u + (-1 : ℝ) • u' := by simp [sub_eq_add_neg]
  rw [e, Bh_add_left, Bh_smul_left]; ring
theorem Jb_sub_left (u u' v : X) : S.Jb (u - u') v = S.Jb u v - S.Jb u' v := by
  have e : u - u' = u + (-1 : ℝ) • u' := by simp [sub_eq_add_neg]
  rw [e, Jb_add_left, Jb_smul_left]; ring
theorem BJ_sub_left (u u' v : X) : S.BJ (u - u') v = S.BJ u v - S.BJ u' v := by
  unfold BJ; rw [Bh_sub_left, Jb_sub_left]; ring

/-- `B_h + J` as a bilinear form on `W_h`. -/
def BJlin : S.Wh →ₗ[ℝ] S.Wh →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => S.BJ (u : X) (v : X))
    (fun u u' v => by simp only [Submodule.coe_add]; exact S.BJ_add_left _ _ _)
    (fun c u v => by simp only [Submodule.coe_smul, smul_eq_mul]; exact S.BJ_smul_left _ _ _)
    (fun u v v' => by simp only [Submodule.coe_add]; exact S.BJ_add_right _ _ _)
    (fun c u v => by simp only [Submodule.coe_smul, smul_eq_mul]; exact S.BJ_smul_right _ _ _)

/-! ### `lem:mismatch` -/

/-- **`lem:mismatch`, `eq:mismatchid`**:
`B_h(U,V) - B_mc(U,V) = ∫_0^T ∫_{∂Ω^h(t)} β_n U·V ds dt`. -/
theorem Bh_eq_Bmc (u v : X) :
    S.Bh u v = S.Bmc u v + ∑ n ∈ range S.N, S.Mβ n u v := by
  have slab : ∀ n, S.Q n (S.L u) v + S.Om n (S.tjump n u) (S.bot n v)
        + (-S.Γ n (S.trρ u) (S.trn v) + P.γN * S.Γ n (S.trρ u) (S.trρ v))
      = -(S.Q n u (S.L v)) - S.Qd n u v - S.Om n (S.prev n u) (S.tjump n v)
        + (S.Γ n (S.trn u) (S.trρ v) + P.γN * S.Γ n (S.trρ u) (S.trρ v)) + S.Mβ n u v
        + (S.Om (n + 1) (S.top n u) (S.top n v) - S.Om n (S.prev n u) (S.prev n v)) := by
    intro n
    have h := S.ibp n u v
    simp only [tjump, LinearMap.sub_apply, map_sub]
    linear_combination h
  unfold Bh Nb Bmc
  rw [← sum_add_distrib, ← sum_add_distrib, sum_congr rfl (fun n _ => slab n)]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    sum_neg_distrib]
  have ht := sum_range_sub (fun k => S.Om k (S.prev k u) (S.prev k v)) S.N
  have h0 : S.prev 0 u = 0 := rfl
  have hs : ∀ n, S.prev (n + 1) = S.top n := fun n => rfl
  simp only [h0, hs, map_zero, LinearMap.zero_apply, sub_zero] at ht
  rw [ht]
  ring

end Setting

end StWave
