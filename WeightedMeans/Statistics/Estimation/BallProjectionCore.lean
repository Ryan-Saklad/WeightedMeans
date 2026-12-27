module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

@[expose] public section

/-! # Radial ball projection in a real inner product space

Projection onto the closed ball of radius `s` centered at the origin, together with its
norm identity, squared-loss monotonicity, and Borel measurability. -/

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Project to the ball centered at zero with radius `s`. -/
def cap (s : ℝ) (e : E) : E :=
  if ‖e‖ ≤ s then e else (s / ‖e‖) • e

theorem norm_cap (e : E) {s : ℝ} (hs : 0 ≤ s) : ‖cap s e‖ = min ‖e‖ s := by
  unfold cap
  split
  · rename_i he
    exact (min_eq_left he).symm
  · rename_i he
    have h := lt_of_not_ge he
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (hs.trans_lt h).ne', min_eq_right h.le]

end

end WeightedMeans.Statistics.Estimation.EuclideanMean

namespace WeightedMeans.Statistics.Estimation.ScalarPrior

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Atom

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cap_sq_le (x y : E) {s : ℝ} (hy : ‖y‖ ≤ s) :
    ‖EuclideanMean.cap s x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  unfold EuclideanMean.cap
  split
  · exact le_rfl
  rename_i h
  have hx := lt_of_not_ge h
  have hs := (norm_nonneg _).trans hy
  have hp := hs.trans_lt hx
  let t := s / ‖x‖
  have ht : 0 ≤ t := div_nonneg hs hp.le
  have ht1 : t ≤ 1 := (div_le_one hp).2 hx.le
  have ht' : t * ‖x‖ = s := div_mul_cancel₀ _ hp.ne'
  have hi : ⟪x,y⟫ ≤ ‖x‖ * s :=
    (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  change ‖t • x - y‖ ^ 2 ≤ _
  rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_of_nonneg ht, ht',
    norm_sub_sq_real]
  have hs' : t * (‖x‖ * s) = s * s := by rw [← mul_assoc, ht']
  nlinarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ht1), sq_nonneg (‖x‖ - s)]

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_cap (s : ℝ) : Measurable (EuclideanMean.cap s : E → E) := by
  unfold EuclideanMean.cap
  exact Measurable.ite (measurableSet_le measurable_id'.norm measurable_const)
    measurable_id' ((measurable_const.div measurable_id'.norm).smul measurable_id')

end

end Atom

end

end WeightedMeans.Statistics.Estimation.ScalarPrior
