module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSharpStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanAffine
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanLipschitz
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSizes

@[expose] public section

/-! # Sharp Euclidean comparison on a common sequence of ordinary means

The scalar half-cube experiment serves every fixed dimension. A different
comparison method may be used in each dimension, and its upper bound
holds on the entire population of unit balls. The hard inputs for an
affine estimator are always vectors on a fixed line.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Filter WeightedMeans.Foundations.Probability

/-- Every smaller factor fails on a tail of the same sequence of sampling
designs, even for affine competitors with unrestricted matrix coefficients. -/
theorem sharp : Sharp := by
  refine ⟨fun n => Fin (n ^ 8) × (Fin (n ^ 4) → Fin (n ^ 8) → Bool),
    fun n => Fin (n ^ 8) → Bool, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => seenHalf, ?_⟩
  intro k hk c hc
  filter_upwards [eventual_separation hk hc, eventually_ge_atTop 2] with n gap hn
  have hn' : 0 < n := by omega
  have hr : 0 < n ^ 8 := by positivity
  have hm : 0 < n ^ 4 := by positivity
  have : Nonempty (Fin (n ^ 8)) := ⟨⟨0, hr⟩⟩
  let e : Score k := EuclideanSpace.single ⟨0, hk⟩ 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  let t := 1 / (n : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨isProbVec_uniformVec, isProbVec_uniformVec, pairedMethod k (k * t),
    comparisonRisk k (n ^ 8) (n ^ 4) t, e, comparisonRisk_pos hk ht, he,
    lipschitz_pairedMethod k hm (by positivity), fun _ hx => error_pairedMethod_le hk hr hm ht hx,
    ?_⟩
  intro z W
  obtain ⟨a, ha, loss⟩ := exists_affine_error_ge hr (ComplexMeans.fits hn) e he z W
  exact ⟨a, ha, gap.trans_le loss⟩

end WeightedMeans.Statistics.Estimation.EuclideanMean
