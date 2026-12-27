module

public import WeightedMeans.Statistics.Estimation.WeightingVectorStatement

@[expose] public section

/-! # Sharpness with a freely chosen intercept

The output has one coordinate and its loss matrix is the identity.
Allowing an arbitrary intercept in every draw still leaves the scalar
obstruction to improving the factor. The outcome examples use point masses
at signs and work for every positive number of observations per drawn unit.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real WeightedMeans.Foundations.Probability

noncomputable section

/-- The ordinary population mean as a one-row target matrix. -/
def unitMeanTarget (ι : Type*) [Fintype ι] : Matrix Unit ι ℝ :=
  Matrix.of (fun _ => uniformVec ι)

/-- No smaller factor holds for affine methods on the unit cube,
even with one output and unit loss. -/
def AffineWeightingHalfPiIsSharp : Prop :=
  ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
    (p : Ω → ℝ) (A : Ω → Finset ι) (Q : VectorMethod (fun ω => ↥(A ω)) Unit),
    IsProbVec p ∧ ∀ (a : Ω → Unit → ℝ) (W : (ω : Ω) → Matrix Unit (A ω) ℝ),
      ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        c * vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1) Q y <
          vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1) (affineWeighting a W) x

/-- With scores bounded by one in absolute value, one population and
one design work for every positive number of repetitions. Point masses at
the signs force the strict lower bound against every affine weighting. -/
def AffineWeightingHalfPiIsSharpOutcomes : Prop :=
  ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
    (p : Ω → ℝ) (A : Ω → Finset ι), IsProbVec p ∧
    ∀ k : ℕ, 0 < k → ∃ Q : VectorMethod (fun ω => ↥(A ω) × Fin k) Unit,
      ∀ (a : Ω → Unit → ℝ) (W : (ω : Ω) → Matrix Unit (↥(A ω) × Fin k) ℝ),
        ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧ ∀ P : ι → Measure ℝ,
          (∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ 1) →
          c * vectorOutcomeError p (fun _ j => (j.1 : ι)) (fun _ => unitMeanTarget ι)
            (fun _ => 1) Q P <
          vectorOutcomeError p (fun _ j => (j.1 : ι)) (fun _ => unitMeanTarget ι)
            (fun _ => 1) (affineWeighting a W) (fun i => Measure.dirac (x i))

end

end WeightedMeans.Statistics.Estimation
