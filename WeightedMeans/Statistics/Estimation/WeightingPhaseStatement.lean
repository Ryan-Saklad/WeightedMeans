module

public import WeightedMeans.Statistics.Estimation.WeightingComplexStatement
public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # Complex weighting with exact observations or independent outcomes

Both comparisons quantify over all upper bounds on a method's risk. A method
may be an arbitrary function, including a function with no worst population
attaining its supremum. The noisy comparison tests the method only on laws
supported on finite subsets of circles.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open MeasureTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

/-- One independent outcome per slot, including independent outcomes in repeated slots.
The target depends on the means of the population laws. -/
def complexOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (Q : ComplexMethod S) (P : ι → Measure ℂ) : ℝ :=
  expectation p fun ω =>
    ∫ y, ‖Q ω y - ∑ i, b ω i * ∫ t, t ∂P i‖ ^ 2 ∂Measure.pi fun l => P (J ω l)

/-- A finite subset of one circle for each coordinate. Squared radii belong to `D`. -/
def finiteCircleLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set ℂ, F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

/-- Every population law has a second moment bounded by the corresponding entry of
a common vector in `D`. -/
def complexOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

/-- A single complex weighting has worst squared error at most `4 / π` times
any uniform bound for any competing method on the same design. -/
def ComplexWeightingWithinFourDivPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (D : Set (ι → ℝ)), IsProbVec p →
      Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty → ∃ w : (ω : Ω) → S ω → ℂ,
        ∀ (Q : ComplexMethod S) (R : ℝ), (∀ x ∈ complexSquaresIn D,
          complexSamplingError p J b Q x ≤ R) → ∀ x ∈ complexSquaresIn D,
            complexSamplingError p J b (complexWeighting w) x ≤ 4 / π * R

/-- The same comparison for means of independent outcomes. A risk bound for the
competitor on finite circle laws controls the weighting on every admissible law. -/
def ComplexWeightingOutcomesWithinFourDivPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (D : Set (ι → ℝ)), IsProbVec p →
      Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty → ∃ w : (ω : Ω) → S ω → ℂ,
        ∀ (Q : ComplexMethod S) (R : ℝ), (∀ P ∈ finiteCircleLaws D,
          complexOutcomeError p J b Q P ≤ R) → ∀ P ∈ complexOutcomeLaws D,
            complexOutcomeError p J b (complexWeighting w) P ≤ 4 / π * R

end WeightedMeans.Statistics.Estimation
