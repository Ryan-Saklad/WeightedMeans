module

public import WeightedMeans.Statistics.Estimation.WeightingComplexSampling
public import WeightedMeans.Statistics.Estimation.WeightingComplexSizes

@[expose] public section

/-! # No factor below `4 / π` works for complex linear estimation

For every smaller factor the same finite design and one radial threshold
estimator witness the failure of every weighting. The comparison bound is
uniform over a complex polydisc. The witnesses for linear rules belong to
its distinguished boundary, where every coordinate has modulus one.

The target is selected by the draw. It is a single Fourier coefficient,
and is allowed to have complex weights.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Filter Real WeightedMeans.Foundations.Probability

/-- Sharpness against arbitrary complex linear rules, using only exact observations. -/
theorem sharp : Sharp := by
  intro c hc
  have hc' := max_lt hc (by positivity : (0 : ℝ) < 4 / π)
  obtain ⟨n, gap, hn⟩ := ((eventually_separates hc').and (eventually_gt_atTop 0)).exists
  let r := n ^ 8
  let m := n ^ 4
  let t := 1 / (n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : IsProbVec (uniformVec (Draw r m)) := isProbVec_uniformVec
  let B := (π / 4 + 2 * π * t + 16 * r * exp (-(m : ℝ) * t ^ 2 / 4)) / r
  refine ⟨n, hn, B, by unfold B; positivity, ?_, ?_⟩
  · intro x hx
    exact (le_div_iff₀' (by positivity : (0 : ℝ) < r)).2
      (thresholdUpper r m hr hm t ht x hx)
  · intro w
    obtain ⟨x, hx, hw⟩ := linearLower r m hr (sample_fits n) _ hp w
    exact ⟨x, hx, gap.trans_le hw⟩

end WeightedMeans.Statistics.Estimation.ComplexFourier
