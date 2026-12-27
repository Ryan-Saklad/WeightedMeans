module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRadial
public import WeightedMeans.Foundations.Probability.SignSums

@[expose] public section

/-! # A finite comparison for small vector coefficients

Project a series of real signs against a standard Gaussian vector and apply
the real comparison on each line. The elementary bound
`2 s √Q ≤ Q / ‖g‖ + s² ‖g‖` uses the radial projection identity directly.
Choosing `s = χₖ/k` yields the form needed for truncating the coordinate
contrasts on a Boolean cube.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Vector-valued sum of independent signs. -/
def signedSum (c : ι → Score k) (u : ι → Bool) : Score k :=
  ∑ i, (boolSign (u i) : ℝ) • c i

private theorem scaled_sqrt (c : ι → Score k) (g : Score k) (s : ℝ) :
    2 * s * √(∑ i, ⟪c i, g⟫ ^ 2) ≤
      (∑ i, radialProjection (c i) g) + s ^ 2 * ‖g‖ := by
  by_cases hg : g = 0
  · simp [radialProjection, hg]
  simp only [radialProjection, ← sum_div]
  rw [← sub_le_iff_le_add, le_div_iff₀ (norm_pos_iff.mpr hg)]
  let Q := ∑ i, ⟪c i, g⟫ ^ 2
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ => sq_nonneg _
  change (2 * s * √Q - s ^ 2 * ‖g‖) * ‖g‖ ≤ Q
  linarith [sq_nonneg (√Q - s * ‖g‖), sq_sqrt hQ]

private theorem projected_bound [DecidableEq ι] (c : ι → Score k) (g : Score k)
    {η s : ℝ} (hη : 0 ≤ η) (hc : ∀ i, ‖c i‖ ≤ η) (hs : 0 ≤ s) :
    2 * s * expectation (uniformVec (ι → Bool)) (fun u => |⟪signedSum c u, g⟫|) ≤
      √(2 / π) * ((∑ i, radialProjection (c i) g) + s ^ 2 * ‖g‖) +
      2 * s * η * ‖g‖ := by
  have hb := expectation_uniformVec_abs_sign_sum_le (fun i => ⟪c i, g⟫)
    (by positivity : 0 ≤ η * ‖g‖) (fun i => (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)))
  have heq (u) : ⟪signedSum c u, g⟫ = ∑ i, ⟪c i, g⟫ * boolSign (u i) := by
    simp only [signedSum, sum_inner, real_inner_smul_left, mul_comm (boolSign _)]
  simp only [heq]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * s)).trans ?_
  linarith [mul_le_mul_of_nonneg_left (scaled_sqrt c g s) (sqrt_nonneg (2 / π))]

private theorem integrated_bound [DecidableEq ι] (hk : 0 < k) (c : ι → Score k)
    {η s : ℝ} (hη : 0 ≤ η) (hc : ∀ i, ‖c i‖ ≤ η) (hs : 0 ≤ s) :
    2 * s * (√(2 / π) * expectation (uniformVec (ι → Bool)) (fun u => ‖signedSum c u‖)) ≤
      √(2 / π) * (chiMean k / k * (∑ i, ‖c i‖ ^ 2) + s ^ 2 * chiMean k) +
        2 * s * η * chiMean k := by
  let P := stdGaussian (Score k)
  let p := uniformVec (ι → Bool)
  let F := fun g => expectation p fun u => |⟪signedSum c u, g⟫|
  let D := fun g => ∑ i, radialProjection (c i) g
  have hterm (u) : Integrable (fun g => p u * |⟪signedSum c u, g⟫|) P :=
    (integrable_inner_stdGaussian _).abs.const_mul _
  have hF : Integrable F P := integrable_finsetSum _ fun u _ => hterm u
  have hD : Integrable D P := integrable_finsetSum _ fun i _ => integrable_radialProjection _
  have hG : Integrable (fun g => ‖g‖) P := IsGaussian.integrable_id.norm
  have hF' : (∫ g, F g ∂P) = √(2 / π) * expectation p (fun u => ‖signedSum c u‖) := by
    unfold F expectation
    rw [integral_finsetSum _ fun u _ => hterm u, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold P
    rw [integral_const_mul, integral_abs_inner]
    ring
  have hD' : (∫ g, D g ∂P) = chiMean k / k * ∑ i, ‖c i‖ ^ 2 := by
    unfold D P
    rw [integral_finsetSum _ fun i _ => integrable_radialProjection _]
    simp only [integral_radialProjection hk, mul_sum]
  have hD2 : Integrable (fun g => D g + s ^ 2 * ‖g‖) P := hD.add (hG.const_mul _)
  have H := integral_mono (hF.const_mul (2 * s))
    ((hD2.const_mul √(2 / π)).add (hG.const_mul (2 * s * η)))
    (fun g => projected_bound c g hη hc hs)
  simp only [Pi.add_apply] at H
  rw [integral_const_mul, hF',
    integral_add (hD2.const_mul _) (hG.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hD (hG.const_mul _),
    integral_const_mul, hD'] at H
  exact H

/-- The loss budget corresponding to half of the coefficient energy, half of
the rank constant and a term linear in the largest coefficient. -/
theorem expected_norm_signedSum_le [DecidableEq ι] (hk : 0 < k) (c : ι → Score k)
    {η : ℝ} (hη : 0 ≤ η) (hc : ∀ i, ‖c i‖ ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => ‖signedSum c u‖) ≤
      ((∑ i, ‖c i‖ ^ 2) + efficiency k) / 2 + η * chiMean k / √(2 / π) := by
  let s := chiMean k / k
  have hp := chiMean_pos hk
  have hs : 0 < s := by unfold s; positivity
  have h := integrated_bound hk c hη hc hs.le
  have he : efficiency k = s * chiMean k := by unfold efficiency s; ring
  rw [he]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * s * √(2 / π))
  rw [mul_assoc (2 * s) √(2 / π)]
  refine h.trans_eq ?_
  change √(2 / π) * (s * _ + s ^ 2 * chiMean k) + _ = _
  field_simp

end WeightedMeans.Statistics.Estimation.EuclideanMean
