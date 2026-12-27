module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanStatement
public import WeightedMeans.Foundations.Probability.Vector
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # Independent outcomes with values in Euclidean space

A slot draws one entire vector, with independent outcomes across slots even
when a population index occurs several times. The target uses the means of
the population laws. Bounds are on second moments of whole vectors.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

/-- The vector of population means. -/
def means (k : ℕ) {ι : Type v} (P : ι → Measure (Score k)) (i : ι) : Score k :=
  ∫ x, x ∂P i

/-- Mean squared loss with independent observations in the designated slots. -/
def outcomeError (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (Q : Method k S) (P : ι → Measure (Score k)) : ℝ :=
  expectation p fun ω =>
    ∫ y, ‖Q ω y - ∑ i, b ω i • means k P i‖ ^ 2 ∂Measure.pi fun l => P (J ω l)

/-- Each law is supported on finitely many points of a sphere. The vector of
squared radii belongs to `D`. -/
def finiteSphereLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set (Score k), F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

/-- A single vector in `D` bounds the second moments of all population laws. -/
def outcomeLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

end WeightedMeans.Statistics.Estimation.EuclideanMean
