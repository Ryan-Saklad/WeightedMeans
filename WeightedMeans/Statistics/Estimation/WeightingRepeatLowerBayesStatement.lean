module

public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # An ancillary experiment and a common two-point law

A draw independent of an unknown signed mean selects an arbitrary list of observations.
The bound is simultaneous over the sample sizes in the design.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision

universe u v w

/-- A common two-point law is hard for the complete randomized experiment. The coefficient
sum condition ensures that the estimand under this law is the same common mean in every draw. -/
def WeightingRepeatLowerBayes : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ), IsProbVec p →
      (∀ ω, ∑ i, b ω i = 1) → ∀ s : ℝ, 0 < s → ∀ Q : Method S,
        ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P {1, -1} = 1 ∧
          expectation p (fun ω => s / ((1 + s) * (Fintype.card (S ω) + s))) ≤
            outcomeError p J b Q (fun _ => P)

/-- Rubin's sharp signed Bernoulli lower bound, allowing an arbitrary finite ancillary draw. -/
def WeightingRepeatLowerFixed : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ), IsProbVec p →
      (∀ ω, ∑ i, b ω i = 1) → ∀ n : ℕ, 0 < n → (∀ ω, Fintype.card (S ω) = n) →
        ∀ Q : Method S, ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P {1, -1} = 1 ∧
          1 / (1 + Real.sqrt n) ^ 2 ≤ outcomeError p J b Q (fun _ => P)

end WeightedMeans.Statistics.Estimation
