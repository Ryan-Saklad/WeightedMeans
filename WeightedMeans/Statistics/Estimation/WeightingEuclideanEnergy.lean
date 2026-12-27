module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSigns
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanCube

@[expose] public section

/-! # Truncated energy on the Boolean cube

The sum of squared lengths of the capped contrasts is tested against the
original population. The signed vector estimate then charges the dimension
constant once for the whole sum.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Real
open WeightedMeans.Foundations.LinearAlgebra WeightedMeans.Foundations.Choice
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

variable {k r : ℕ}

theorem contrast_dual (x : (Fin r → Bool) → Score k) (c : Fin r → Score k) :
    (∑ i, ⟪c i, contrast x i⟫) =
      expectation (uniformVec (Fin r → Bool)) fun u => ⟪signedSum c u, x u⟫ := by
  simp only [contrast, weightedSum, signedSum, inner_sum, sum_inner,
    real_inner_smul_left, real_inner_smul_right, expectation, mul_sum]
  rw [sum_comm]

/-- A bound uniform over all populations with Euclidean norms at most one. -/
theorem contrast_energy_le (hk : 0 < k) {x : (Fin r → Bool) → Score k} (hx : ∀ u, ‖x u‖ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, ‖cap s (contrast x i)‖ ^ 2 ≤ efficiency k + 2 * s * chiMean k / √(2 / π) := by
  let c := fun i => cap s (contrast x i)
  let T := ∑ i, ‖c i‖ ^ 2
  have hc (i) : ‖c i‖ ≤ s := by unfold c; rw [norm_cap _ hs]; exact min_le_right _ _
  have h : T ≤ (T + efficiency k) / 2 + s * chiMean k / √(2 / π) := by
    calc
      T ≤ ∑ i, ⟪c i, contrast x i⟫ := sum_le_sum (fun i _ => cap_square_le _ hs)
      _ = _ := contrast_dual x c
      _ ≤ expectation (uniformVec (Fin r → Bool)) (fun u => ‖signedSum c u‖) := by
        refine expectation_mono isProbVec_uniformVec.nonneg fun u => ?_
        refine (real_inner_le_norm _ _).trans ?_
        exact mul_le_of_le_one_right (norm_nonneg _) (hx _)
      _ ≤ _ := expected_norm_signedSum_le hk c hs hc
  change T ≤ _
  rw [show 2 * s * chiMean k / √(2 / π) = 2 * (s * chiMean k / √(2 / π)) by ring]
  linarith

end WeightedMeans.Statistics.Estimation.EuclideanMean
