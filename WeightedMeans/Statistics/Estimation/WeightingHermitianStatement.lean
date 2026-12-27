module

public import WeightedMeans.Statistics.Estimation.WeightingPhaseStatement
public import Mathlib.Analysis.Complex.Order

@[expose] public section

/-! # Complex vector targets under Hermitian loss

The target matrix and the positive semidefinite loss matrix may depend on
the draw. The population is common to all components of every target.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real
open scoped ComplexOrder
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w z

abbrev ComplexVectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℂ) → (κ → ℂ)

/-- Each draw supplies a complex matrix of weights on the observed slots. -/
def complexVectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℂ) : ComplexVectorMethod S κ :=
  fun ω y => W ω *ᵥ y

/-- Real value of the Hermitian quadratic form. -/
def hermitianLoss {κ : Type z} [Fintype κ] (L : Matrix κ κ ℂ) (e : κ → ℂ) : ℝ :=
  (star e ⬝ᵥ L *ᵥ e).re

/-- Error for a vector target and exact coordinate observations. -/
def hermitianSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ) (Q : ComplexVectorMethod S κ)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => hermitianLoss (L ω) (Q ω (fun l => x (J ω l)) - B ω *ᵥ x)

/-- Error for a vector target of means and independent outcomes. -/
def hermitianOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ)
    (Q : ComplexVectorMethod S κ) (P : ι → Measure ℂ) : ℝ :=
  expectation p fun ω => ∫ y, hermitianLoss (L ω)
    (Q ω y - B ω *ᵥ fun i => ∫ t, t ∂P i) ∂Measure.pi fun l => P (J ω l)

/-- Simultaneous comparison for every component under draw-dependent PSD loss. -/
def HermitianWeightingWithinFourDivPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
    (L : Ω → Matrix κ κ ℂ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty →
        ∃ W : (ω : Ω) → Matrix κ (S ω) ℂ, ∀ (Q : ComplexVectorMethod S κ) (R : ℝ),
          (∀ x ∈ complexSquaresIn D, hermitianSamplingError p J B L Q x ≤ R) →
            ∀ x ∈ complexSquaresIn D,
              hermitianSamplingError p J B L (complexVectorWeighting W) x ≤ 4 / π * R

/-- Independent outcomes, with one estimator for every feasible population of laws. -/
def HermitianWeightingOutcomesWithinFourDivPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
    (L : Ω → Matrix κ κ ℂ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty →
        ∃ W : (ω : Ω) → Matrix κ (S ω) ℂ, ∀ (Q : ComplexVectorMethod S κ) (R : ℝ),
          (∀ P ∈ finiteCircleLaws D, hermitianOutcomeError p J B L Q P ≤ R) →
            ∀ P ∈ complexOutcomeLaws D,
              hermitianOutcomeError p J B L (complexVectorWeighting W) P ≤ 4 / π * R

end WeightedMeans.Statistics.Estimation
