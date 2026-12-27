module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSScore
import Mathlib.Tactic

@[expose] public section

/-! # Moments of a partial sum of signs in a random population

The sign sum and its covariance with the population total are computed by
differentiating their means. No symmetry of the sampling design is assumed.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {N : ℕ}

theorem partial_first (A : Finset (Fin N)) (x : ℝ) :
    response (partialTotal A) x = A.card * x := by
  have each (i : Fin N) : expectation (mass x) (fun z => (boolSign (z i) : ℝ)) = x := by
    have h := unseen_mean x i (fun _ => 1) (by simp)
    simpa only [response, mul_one, expectation_const_of_sum (mass_normalized x)] using h
  have h := expectation_sum A (mass x) (fun i z => (boolSign (z i) : ℝ))
  simp only [each, sum_const, nsmul_eq_mul] at h
  exact h

theorem total_partial (A : Finset (Fin N)) (x : ℝ) :
    response (fun z => total z * partialTotal A z) x =
      A.card * (1 - x ^ 2) + N * A.card * x ^ 2 := by
  have eq : response (partialTotal A) = fun t => (A.card : ℝ) * t := funext (partial_first A)
  obtain ⟨d, hd, h⟩ := response_derivative (partialTotal A) x
  rw [eq] at hd h
  rw [Fintype.card_fin] at h
  have he : d = A.card := by simpa using hd.unique ((hasDerivAt_id' x).const_mul (A.card : ℝ))
  rw [he] at h
  linarith only [h]

theorem partial_stable {A : Finset (Fin N)} {i : Fin N} (hi : i ∉ A) (z : Fin N → Bool) :
    partialTotal A (toggle i z) = partialTotal A z := by
  refine sum_congr rfl fun j hj => ?_
  have h : j ≠ i := fun e => hi (e ▸ hj)
  simp [toggle, h]

theorem partial_second (A : Finset (Fin N)) (x : ℝ) :
    response (fun z => partialTotal A z * partialTotal A z) x =
      A.card * (1 - x ^ 2) + (A.card * x) ^ 2 := by
  rw [partial_mean x A _ (fun _ hi => partial_stable hi),
    total_partial, partial_first]
  ring

/-- Risk of assigning coefficient `u` to every observed sign, with target coefficient `v`. -/
theorem sign_risk (A : Finset (Fin N)) (x u v : ℝ) (hv : N * v = 1) :
    response (fun z => (u * partialTotal A z - v * total z) ^ 2) x =
      (A.card * (u - v) ^ 2 + (1 - A.card * v) * v) * (1 - x ^ 2) +
      (1 - A.card * u) ^ 2 * x ^ 2 := by
  have expand (z : Fin N → Bool) : (u * partialTotal A z - v * total z) ^ 2 =
      u ^ 2 * (partialTotal A z * partialTotal A z) -
      (2 * u * v) * (total z * partialTotal A z) + v ^ 2 * (total z * total z) := by ring
  have one := partial_second A x
  have two := total_partial A x
  have three := total_second (S := Fin N) x
  unfold response at one two three ⊢
  simp only [expand, expectation_add, expectation_sub, expectation_const_mul, one, two,
    three, Fintype.card_fin]
  linear_combination (v * (1 - x ^ 2) + (N * v + 1 - 2 * A.card * u) * x ^ 2) * hv

theorem sign_mixed (A : Finset (Fin N)) (x u v : ℝ) (hv : N * v = 1)
    (f : (Fin N → Bool) → ℝ) (inv : ∀ i ∉ A, ∀ z, f (toggle i z) = f z) :
    ∃ d, HasDerivAt (response f) d x ∧
      response (fun z => (u * partialTotal A z - v * total z) * f z) x =
        (u - v) * ((1 - x ^ 2) * d) - (1 - A.card * u) * x * response f x := by
  obtain ⟨d, hd, h⟩ := response_derivative f x
  refine ⟨d, hd, ?_⟩
  rw [Fintype.card_fin] at h
  have part := partial_mean x A f inv
  rw [h]
  unfold response at part ⊢
  have expand (z : Fin N → Bool) : (u * partialTotal A z - v * total z) * f z =
      u * (partialTotal A z * f z) - v * (total z * f z) := by ring
  simp only [expand, expectation_sub, expectation_const_mul]
  rw [part]
  linear_combination -(x * expectation (mass x) f) * hv

end RepeatLower

end WeightedMeans.Statistics.Estimation
