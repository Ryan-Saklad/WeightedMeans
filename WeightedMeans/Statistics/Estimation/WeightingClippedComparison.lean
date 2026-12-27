module

public import WeightedMeans.Statistics.Estimation.WeightingClippedFourier
public import WeightedMeans.Statistics.Estimation.WeightingClippedSampling
public import WeightedMeans.Statistics.Estimation.WeightingClippedExcess
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # Two finite comparisons with every set of sampling weights

The explicit conclusions depend on the named Boolean Fourier bound
`LevelOneHalfCap`. Only the smaller size requires the additional
squared excess estimate, separated from the algebra below.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {r m : ℕ} {t B C : ℝ}

/-- The clipped coefficient sum costs at most three quarters under
the named Fourier assumption. -/
theorem halfMethod_clipped_cap (hr : 0 < r) (hm : 0 < m) (ht : 0 ≤ t)
    (hsmall : t ^ 2 + 1 / (4 * m) ≤ 1 / 4) (hc : LevelOneHalfCap r)
    (hB : HalfSampleExcess m t B) {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) :
    r * samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
      (fun _ => uniformVec _) (halfMethod t) x ≤ 3 / 4 + r * B := by
  refine (hB.sample_bound hr hm ht hx).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (hc.clipped hx)
  exact sum_le_sum fun i _ => min_le_min le_rfl hsmall

/-- Comparison using only the scalar remainder, Fourier bound and
the established lower bound for weightings of the same observations. -/
theorem clippedComparison_of_gap (hr : 0 < r) (hm : 0 < m) (room : 2 * m ≤ 2 ^ r)
    (ht : 0 ≤ t) (hsmall : t ^ 2 + 1 / (4 * m) ≤ 1 / 4)
    (hc : LevelOneHalfCap r) (hB : HalfSampleExcess m t B) (hC : 0 ≤ C)
    (hgap : C * ((3 / 4 + r * B) / r) <
      (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2) :
    ClippedComparison (seenHalf (r := r) (m := m)) (halfMethod t) C := by
  intro w
  obtain ⟨x, hx, hw⟩ := exists_samplingError_weighting_ge hr room w
  refine ⟨x, hx, fun y hy => ?_⟩
  have h := halfMethod_clipped_cap hr hm ht hsmall hc hB hy
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((le_div_iff₀' (by positivity : 0 < (r : ℝ))).2 h) hC) (hgap.trans_le hw)

private theorem exp47_lower : 2500 < exp (47 / 6) := by
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 47 / 6) 16)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The exponential certificate at tilt 29. -/
theorem halfSampleExcess_thirteen :
    HalfSampleExcess 13 (12 / 25) (8 / (29 ^ 2 * 2500)) := by
  intro α _ w hw g hg
  have h := halfSampleExcess_exp (m := 13) (by decide) (a := 29) (by norm_num) (12 / 25) hw hg
  have he : exp (-2 - 29 * (12 / 25) + 29 ^ 2 / (8 * (↑(13 : ℕ) : ℝ))) ≤ 1 / 2500 := by
    refine (Real.exp_le_exp.mpr (by norm_num :
      (-2 - 29 * (12 / 25) + 29 ^ 2 / (8 * (↑(13 : ℕ) : ℝ))) ≤ -(47 / 6))).trans ?_
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) exp47_lower.le
  refine h.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 8 / 29 ^ 2)).trans_eq ?_)
  ring

private theorem coarse_weighting_bound {R M : ℝ} (hr : 24 ≤ r) (hm : 2 * m ≤ 2 ^ 24)
    (hr' : √r ≤ R) (hm' : √m ≤ M) :
    (1 - 2 * m / (2 : ℝ) ^ 24) ^ 2 / (1 + R + 2 * M) ^ 2 ≤
      (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 := by
  have hp : (2 : ℝ) ^ 24 ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hm2 : 2 * (m : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm
  refine div_le_div₀ (sq_nonneg _) ?_ (by positivity) ?_
  · apply pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hm2))
    exact sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hp) 1
  · exact pow_le_pow_left₀ (by positivity)
      (add_le_add (add_le_add le_rfl hr') (mul_le_mul_of_nonneg_left hm' (by norm_num))) _

private theorem room_of_twenty_four (hr : 24 ≤ r) (hm : 2 * m ≤ 2 ^ 24) : 2 * m ≤ 2 ^ r :=
  hm.trans (Nat.pow_le_pow_right (by decide) hr)

/-- For 3249 features and thirteen extra draws the ratio exceeds
1.0021, conditional only on the named first-level bound at 3249. -/
theorem clippedComparison_3249 (hc : LevelOneHalfCap 3249) :
    ClippedComparison (seenHalf (r := 3249) (m := 13)) (halfMethod (12 / 25)) 1.0021 := by
  refine clippedComparison_of_gap (by decide) (by decide)
    (room_of_twenty_four (by decide) (by decide)) (by norm_num) (by norm_num)
    hc halfSampleExcess_thirteen (by norm_num) ?_
  refine lt_of_lt_of_le ?_ (coarse_weighting_bound (R := 57) (M := 3.606)
    (by decide) (by decide) (by rw [Real.sqrt_le_iff]; norm_num)
    (by rw [Real.sqrt_le_iff]; norm_num))
  norm_num

/-- The smaller example separates the Fourier and squared excess
hypotheses explicitly. The latter follows on paper by convex rounding
(Bentkus 2004, Lemma 4.3) and a finite binomial calculation. -/
theorem clippedComparison_2500 (hc : LevelOneHalfCap 2500)
    (hB : HalfSampleExcess 10 (237 / 500) (4 / 10 ^ 6)) :
    ClippedComparison (seenHalf (r := 2500) (m := 10)) (halfMethod (237 / 500)) 1.001 := by
  refine clippedComparison_of_gap (by decide) (by decide)
    (room_of_twenty_four (by decide) (by decide)) (by norm_num) (by norm_num)
    hc hB (by norm_num) ?_
  refine lt_of_lt_of_le ?_ (coarse_weighting_bound (R := 50) (M := 3.16228)
    (by decide) (by decide) (by rw [Real.sqrt_le_iff]; norm_num)
    (by rw [Real.sqrt_le_iff]; norm_num))
  norm_num

end WeightedMeans.Statistics.Estimation
