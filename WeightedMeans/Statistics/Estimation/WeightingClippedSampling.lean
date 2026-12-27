module

public import WeightedMeans.Statistics.Estimation.WeightingClippedScalar
public import WeightedMeans.Statistics.Estimation.WeightingClippedNoise
import WeightedMeans.Foundations.Probability.UniformLaws
import WeightedMeans.Foundations.Decision.UniformExpectation
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # Finite risk for the actual half-sample rule -/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {r m : ℕ}

/-- Squared excess at coordinate i from m independent upper-half draws. -/
def halfExcessAt (m : ℕ) (t : ℝ) (x : (Fin r → Bool) → ℝ) (i : Fin r) : ℝ :=
  expectation (uniformVec (Fin m → Fin r → Bool)) fun z =>
    max (|halfSampleNoise (uniformVec _) (fun u => x (Function.update u i true)) z| - t) 0 ^ 2

/-- The exact error, including draws with repeated observations. -/
theorem halfMethod_observation_error (t : ℝ) (x : (Fin r → Bool) → ℝ)
    (i : Fin r) (z : Fin m → Fin r → Bool) :
    halfMethod t (i, z) (fun j => x j) - ∑ u, uniformVec (Fin r → Bool) u * x u =
      towardsZero t (imbalance x i +
        halfSampleNoise (uniformVec _) (fun u => x (Function.update u i true)) z) -
        imbalance x i := by
  let low := expectation (uniformVec _) fun u => x (Function.update u i false)
  let high := expectation (uniformVec _) fun u => x (Function.update u i true)
  let empirical := (∑ j, x (Function.update (z j) i true)) / (m : ℝ)
  have h₁ : expectation (uniformVec _) x = low + imbalance x i := (halfCube_mean_identities x i).1
  have h₂ : high = low + 2 * imbalance x i := (halfCube_mean_identities x i).2
  change low + towardsZero t ((empirical - low) / 2) - expectation (uniformVec _) x =
    towardsZero t (imbalance x i + (empirical - high) / 2) - imbalance x i
  rw [h₁, h₂, show imbalance x i + (empirical - (low + 2 * imbalance x i)) / 2 =
    (empirical - low) / 2 by ring]
  ring

/-- Conditional error at one feature with the exact squared excess. -/
theorem halfMethod_coordinate_risk (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) (i : Fin r) :
    expectation (uniformVec (Fin m → Fin r → Bool))
      (fun z => (halfMethod t (i, z) (fun j => x j) -
        ∑ u, uniformVec (Fin r → Bool) u * x u) ^ 2) ≤
        min (imbalance x i ^ 2) (t ^ 2 + 1 / (4 * m)) + halfExcessAt m t x i := by
  let g (u : Fin r → Bool) := x (Function.update u i true)
  have hw : IsProbVec (uniformVec (Fin r → Bool)) := isProbVec_uniformVec
  have hz := (halfSampleNoise_moments hw hm g).1
  have hv := halfSampleNoise_variance_le hw hm (g := g) (fun u => hx _)
  have h := towardsZero_risk_le (isProbVec_tensor fun _ => hw) hz ht hv (imbalance x i)
  rw [tensor_uniformVec] at h
  simp_rw [halfMethod_observation_error]
  exact h

/-- Sum the scalar inequalities without replacing the remainders by a
uniform estimate. The clipped Fourier inequality is unnecessary here. -/
theorem samplingError_halfMethod_clipped (hr : 0 < r) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) :
    r * samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
      (fun _ => uniformVec _) (halfMethod t) x ≤
        (∑ i, min (imbalance x i ^ 2) (t ^ 2 + 1 / (4 * m))) +
        ∑ i, halfExcessAt m t x i := by
  rw [samplingError, expectation_uniformVec_prod, expectation_uniformVec_fin,
    mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0), ← sum_add_distrib]
  exact sum_le_sum fun i _ => halfMethod_coordinate_risk hm ht hx i

/-- Any upper bound on the expected excess gives a finite risk bound for
the method. The remainder is charged once per sampled coordinate. -/
theorem HalfSampleExcess.sample_bound (hr : 0 < r) (hm : 0 < m) {t B : ℝ} (ht : 0 ≤ t)
    (hB : HalfSampleExcess m t B) {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) :
    r * samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
      (fun _ => uniformVec _) (halfMethod t) x ≤
        (∑ i, min (imbalance x i ^ 2) (t ^ 2 + 1 / (4 * m))) + r * B := by
  refine (samplingError_halfMethod_clipped hr hm ht hx).trans
    (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ _ : Fin r, B := by
      refine sum_le_sum fun i _ => ?_
      have h := hB (w := uniformVec (Fin r → Bool)) isProbVec_uniformVec
        (g := fun u => x (Function.update u i true)) (fun u => hx _)
      rw [tensor_uniformVec] at h
      exact h
    _ = _ := by simp

end WeightedMeans.Statistics.Estimation
