module

public import WeightedMeans.Statistics.Estimation.BallProjectionCore
public import Mathlib.Tactic

@[expose] public section

/-! # Radial soft thresholding in a real inner product space

If the measured vector lies in the closed ball of radius `t` about the
target, the residual after shrinking is bounded by the smaller of the
target norm and `2t`.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Shrink by distance `t` along the input direction, stopping at zero. -/
def soft (t : ℝ) (d : E) : E :=
  if ‖d‖ ≤ t then 0 else (1 - t / ‖d‖) • d

theorem cap_square_le (e : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖cap s e‖ ^ 2 ≤ ⟪cap s e, e⟫ := by
  rw [norm_cap e hs]
  unfold cap
  split
  · rename_i he
    rw [min_eq_left he, real_inner_self_eq_norm_sq]
  · rename_i he
    have h := lt_of_not_ge he
    rw [min_eq_right h.le, real_inner_smul_left, real_inner_self_eq_norm_sq,
      sq, sq, ← mul_assoc, div_mul_cancel₀ _ (hs.trans_lt h).ne']
    exact mul_le_mul_of_nonneg_left h.le hs

theorem norm_soft_le (d : E) {t : ℝ} (ht : 0 ≤ t) : ‖soft t d‖ ≤ ‖d‖ := by
  unfold soft
  split
  · simp
  · rename_i h
    have hd := lt_of_not_ge h
    have ha := (div_le_one (ht.trans_lt hd)).2 hd.le
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))

private theorem squared_distance (d e : E) (a : ℝ) :
    ‖(1 - a) • d - e‖ ^ 2 =
      (1 - a) * ‖d - e‖ ^ 2 + a * ‖e‖ ^ 2 - a * (1 - a) * ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sub_sq_real]
  ring

theorem soft_error_le {d e : E} {t : ℝ} (ht : 0 ≤ t) (h : ‖d - e‖ ≤ t) :
    ‖soft t d - e‖ ≤ min ‖e‖ (2 * t) := by
  by_cases hd : ‖d‖ ≤ t
  · have he : ‖e‖ ≤ 2 * t := by
      have h' := norm_sub_le d (d - e)
      rw [sub_sub_cancel] at h'
      linarith
    simp [soft, hd, he]
  have htd := lt_of_not_ge hd
  have hd0 := ht.trans_lt htd
  let a := t / ‖d‖
  have ha : 0 ≤ a := div_nonneg ht hd0.le
  have ha' : a ≤ 1 := (div_le_one hd0).2 htd.le
  have hat : a * ‖d‖ = t := div_mul_cancel₀ t hd0.ne'
  rw [soft, ite_eq_right hd]
  apply le_min
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [squared_distance]
    have hb : ‖d - e‖ ^ 2 ≤ a * ‖d‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      rw [sq, sq, ← mul_assoc, hat]
      exact mul_le_mul_of_nonneg_left htd.le ht
    change (1 - a) * ‖d - e‖ ^ 2 + a * ‖e‖ ^ 2 - a * (1 - a) * ‖d‖ ^ 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 ha'),
      mul_le_of_le_one_left (sq_nonneg ‖e‖) ha']
  · have hd' : ‖(1 - a) • d - d‖ = t := by
      rw [sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg,
        norm_smul, Real.norm_of_nonneg ha, hat]
    calc
      _ = ‖((1 - a) • d - d) + (d - e)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end WeightedMeans.Statistics.Estimation.EuclideanMean
