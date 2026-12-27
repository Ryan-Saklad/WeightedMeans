module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanChi
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-! # A Gaussian projection with one radial denominator

Its expectation depends only on the length of the vector. Sum over an
orthonormal basis to compute the coefficient. Division by zero is interpreted
as zero, including in the pointwise bounds before integration.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Module MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {k : ℕ}

/-- A quadratic projection divided by the length of the test vector. -/
def radialProjection (v g : Score k) : ℝ := ⟪v, g⟫ ^ 2 / ‖g‖

theorem radialProjection_le (v g : Score k) : radialProjection v g ≤ ‖v‖ ^ 2 * ‖g‖ := by
  by_cases hg : g = 0
  · simp [radialProjection, hg]
  rw [radialProjection, div_le_iff₀ (norm_pos_iff.mpr hg), mul_assoc, ← sq, ← mul_pow]
  exact sq_le_sq.2 ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem measurable_radialProjection (v : Score k) : Measurable (radialProjection v) :=
  (show Measurable (fun g : Score k => ⟪v, g⟫ ^ 2) by fun_prop).div measurable_norm

theorem integrable_radialProjection (v : Score k) :
    Integrable (radialProjection v) (stdGaussian (Score k)) := by
  have h : Integrable (fun g => ‖v‖ ^ 2 * ‖g‖) (stdGaussian (Score k)) :=
    IsGaussian.integrable_id.norm.const_mul _
  refine h.mono' (measurable_radialProjection v).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ radialProjection v g by unfold radialProjection; positivity)]
  exact radialProjection_le _ _

theorem integral_radialProjection_eq (v w : Score k) (h : ‖v‖ = ‖w‖) :
    (∫ g, radialProjection v g ∂stdGaussian (Score k)) =
      ∫ g, radialProjection w g ∂stdGaussian (Score k) := by
  let R := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hR : R v = w := Submodule.reflection_sub h
  have hm := stdGaussian_map R
  have eq (g : Score k) : radialProjection w (R g) = radialProjection v g := by
    rw [← hR, radialProjection, radialProjection, R.inner_map_map, R.norm_map]
  calc
    _ = ∫ g, radialProjection w (R g) ∂stdGaussian (Score k) := by simp only [eq]
    _ = ∫ g, radialProjection w g ∂(stdGaussian (Score k)).map R := by
      rw [integral_map R.continuous.measurable.aemeasurable (measurable_radialProjection w).aestronglyMeasurable]
    _ = _ := by rw [hm]

/-- The common one-coordinate contribution to the Gaussian mean length. -/
theorem integral_radialProjection (hk : 0 < k) (v : Score k) :
    (∫ g, radialProjection v g ∂stdGaussian (Score k)) = chiMean k / k * ‖v‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (Score k)
  let a := fun i => ‖v‖ • b i
  have ha (i) : ‖a i‖ = ‖v‖ := by
    rw [show a i = ‖v‖ • b i from rfl, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
      b.orthonormal.1 i, mul_one]
  have heq (g) : ∑ i, radialProjection (a i) g = ‖v‖ ^ 2 * ‖g‖ := by
    by_cases hg : g = 0
    · simp [radialProjection, hg]
    simp only [a, radialProjection, real_inner_smul_left, mul_pow, ← sum_div, ← mul_sum,
      b.sum_sq_inner_right]
    have hg' := norm_pos_iff.mpr hg
    field_simp
  have h : (k : ℝ) * (∫ g, radialProjection v g ∂stdGaussian (Score k)) =
      ‖v‖ ^ 2 * chiMean k := by
    calc
      _ = ∑ i, ∫ g, radialProjection (a i) g ∂stdGaussian (Score k) := by
        simp only [fun i => integral_radialProjection_eq (a i) v (ha i), sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp [Score]
      _ = ∫ g, ∑ i, radialProjection (a i) g ∂stdGaussian (Score k) := by
        rw [integral_finsetSum _ fun i _ => integrable_radialProjection _]
      _ = _ := by simp only [heq, integral_const_mul, chiMean]
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity : (k : ℝ) ≠ 0), mul_comm, h, mul_comm]

end WeightedMeans.Statistics.Estimation.EuclideanMean
