module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Uniform

@[expose] public section

/-! # Sample averages as uniform expectations

The average `(∑ a, f a) / |α|` of a statistic over a finite index set is its
expectation under the uniform vector `uniformVec α`. The sample average of `n`
draws `(∑ i, v i) / n` is the case `α = Fin n`. Sample-average definitions bridge
to the shared `expectation` through these two lemmas. -/

namespace WeightedMeans.Foundations.Decision

open Finset WeightedMeans.Foundations.Probability

variable {α : Type*} [Fintype α]

/-- The uniform expectation is the plain average. -/
theorem expectation_uniformVec (f : α → ℝ) :
    expectation (uniformVec α) f = (∑ a, f a) / (Fintype.card α : ℝ) := by
  simp only [expectation, uniformVec, ← mul_sum]
  ring

/-- The sample average of `n` values is their uniform expectation on `Fin n`. -/
theorem expectation_uniformVec_fin {n : ℕ} (v : Fin n → ℝ) :
    expectation (uniformVec (Fin n)) v = (∑ i, v i) / (n : ℝ) := by
  rw [expectation_uniformVec, Fintype.card_fin]

end WeightedMeans.Foundations.Decision
