module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanEnergy
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSampling

@[expose] public section

/-! # Uniform risk of the Euclidean comparison method

The sum of the truncated energies is divided by the cube dimension because
the design requests one uniformly random coordinate. The sampling term is
the same on each coordinate.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Real WeightedMeans.Foundations.LinearAlgebra
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

/-- The explicit comparison budget on a Boolean cube. The subscript `k`
is the vector dimension and `r` is the cube dimension. -/
def comparisonRisk (k r m : ℕ) (t : ℝ) : ℝ :=
  (efficiency k + 4 * k * t * chiMean k / √(2 / π)) / r +
    8 * k * exp (-(m : ℝ) * t ^ 2 / 2)

theorem comparisonRisk_pos {k r m : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    0 < comparisonRisk k r m t := by
  have := efficiency_pos hk
  have := chiMean_pos hk
  unfold comparisonRisk
  positivity

theorem pairedMethod_eval {k r m : ℕ} (x : (Fin r → Bool) → Score k) (t : ℝ)
    (i : Fin r) (Z : Fin m → Fin r → Bool) :
    pairedMethod k t (i, Z) (fun u => x u) =
      weightedSum (uniformVec (Fin r → Bool)) (fun u => x (Function.update u i false)) +
      soft t (weightedSum (uniformVec (Fin m)) (fun l => paired x i (Z l))) := rfl

/-- Worst-case risk bound valid on the full product of unit Euclidean balls. -/
theorem error_pairedMethod_le {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (hm : 0 < m)
    {t : ℝ} (ht : 0 ≤ t) {x : (Fin r → Bool) → Score k} (hx : ∀ u, ‖x u‖ ≤ 1) :
    error k (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (pairedMethod k (k * t)) x ≤
      comparisonRisk k r m t := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : IsProbVec (uniformVec (Fin r)) := isProbVec_uniformVec
  have place (i : Fin r) :
      expectation (uniformVec (Fin m → Fin r → Bool)) (fun Z =>
          ‖pairedMethod k (k * t) (i, Z) (fun u => x u) -
            weightedSum (uniformVec (Fin r → Bool)) x‖ ^ 2) ≤
        ‖cap (2 * (k * t)) (contrast x i)‖ ^ 2 + 8 * k * exp (-(m : ℝ) * t ^ 2 / 2) := by
    rw [mean_eq_low_add_contrast x i, ← mean_paired x i]
    simp only [pairedMethod_eval, add_sub_add_left_eq_sub]
    exact threshold_mean_le hk hm (paired x i) (norm_paired_le hx i) ht
  rw [error, expectation_uniformVec_prod, comparisonRisk]
  refine (expectation_mono hp.nonneg place).trans ?_
  rw [expectation_add, expectation_const_of_sum hp.sum_eq_one, expectation_uniformVec_fin]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  exact (contrast_energy_le hk hx (by positivity : 0 ≤ 2 * (k * t))).trans_eq (by ring)

end WeightedMeans.Statistics.Estimation.EuclideanMean
