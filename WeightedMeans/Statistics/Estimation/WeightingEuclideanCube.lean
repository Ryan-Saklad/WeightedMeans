module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanThreshold
public import WeightedMeans.Statistics.Estimation.WeightingSharp
public import WeightedMeans.Foundations.LinearAlgebra.WeightedSum

@[expose] public section

/-! # Observed edge contrasts for the Euclidean half-cube design

As in the real example, the draw reveals the entire low half at one
coordinate and high endpoints of sampled edges. Both endpoints of every
such edge are visible, so each half-increment can be measured exactly.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset
open WeightedMeans.Foundations.LinearAlgebra WeightedMeans.Foundations.Choice
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {k r m : ℕ}

/-- Evaluation of a weighted sum of Euclidean vectors at one coordinate. -/
theorem weightedSum_coordinate {A : Type*} [Fintype A] (p : A → ℝ) (v : A → Score k)
    (i : Fin k) :
    (weightedSum p v) i = expectation p (fun a => v a i) := by
  simp only [weightedSum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    expectation]

/-- The Fourier coefficient of the real sign at coordinate `j`. -/
def contrast (x : (Fin r → Bool) → Score k) (j : Fin r) : Score k :=
  weightedSum (uniformVec (Fin r → Bool)) (fun u => (boolSign (u j) : ℝ) • x u)

/-- Half of the increment from the low to the high end of an edge. -/
def paired (x : (Fin r → Bool) → Score k) (j : Fin r) (u : Fin r → Bool) : Score k :=
  (2 : ℝ)⁻¹ • (x (Function.update u j true) - x (Function.update u j false))

theorem norm_paired_le {x : (Fin r → Bool) → Score k} (hx : ∀ u, ‖x u‖ ≤ 1)
    (j : Fin r) (u : Fin r → Bool) : ‖paired x j u‖ ≤ 1 := by
  rw [paired, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h := (norm_sub_le (x (Function.update u j true))
    (x (Function.update u j false))).trans (add_le_add (hx _) (hx _))
  linarith

theorem contrast_coordinate (x : (Fin r → Bool) → Score k) (j : Fin r) (i : Fin k) :
    contrast x j i = imbalance (fun u => x u i) j := by
  simp only [contrast, weightedSum_coordinate, PiLp.smul_apply, smul_eq_mul, imbalance,
    mul_comm (boolSign _)]

theorem mean_eq_low_add_contrast (x : (Fin r → Bool) → Score k) (j : Fin r) :
    weightedSum (uniformVec (Fin r → Bool)) x =
      weightedSum (uniformVec (Fin r → Bool)) (fun u => x (Function.update u j false)) +
        contrast x j := by
  ext i
  rw [PiLp.add_apply, weightedSum_coordinate, weightedSum_coordinate, contrast_coordinate]
  exact (halfCube_mean_identities (fun u => x u i) j).1

theorem mean_paired (x : (Fin r → Bool) → Score k) (j : Fin r) :
    weightedSum (uniformVec (Fin r → Bool)) (paired x j) = contrast x j := by
  ext i
  simp only [weightedSum_coordinate, paired, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    expectation_const_mul, expectation_sub, contrast_coordinate]
  have h := (halfCube_mean_identities (fun u => x u i) j).2
  linarith

/-- The vector at the low end of a specified edge from the observed entries. -/
def low (ω : Fin r × (Fin m → Fin r → Bool)) (y : ↥(seenHalf ω) → Score k)
    (u : Fin r → Bool) : Score k :=
  y ⟨Function.update u ω.1 false, update_false_mem_seenHalf ω u⟩

/-- The paired half-difference for one sampled edge, allowing repeated edges. -/
def samplePair (ω : Fin r × (Fin m → Fin r → Bool)) (y : ↥(seenHalf ω) → Score k)
    (l : Fin m) : Score k :=
  (2 : ℝ)⁻¹ • (y ⟨Function.update (ω.2 l) ω.1 true, update_true_mem_seenHalf ω l⟩ - low ω y (ω.2 l))

/-- Add the radially thresholded average of observed paired half-differences
to the exactly observed low-half mean. -/
def pairedMethod (k : ℕ) (t : ℝ) :
    Method k fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) :=
  fun ω y => weightedSum (uniformVec (Fin r → Bool)) (low ω y) +
    soft t (weightedSum (uniformVec (Fin m)) (samplePair ω y))

end WeightedMeans.Statistics.Estimation.EuclideanMean
