module

public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import WeightedMeans.Statistics.Estimation.WeightingComplexStatement

@[expose] public section

/-! # One sampling design for sharp real and complex mean comparisons

Both experiments reveal the same subset of units. Each asks for the ordinary
unweighted population mean. Linear weights may depend arbitrarily on the draw.
The witnesses against complex rules may themselves be real sign populations.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Real WeightedMeans.Foundations.Probability

/-- Risk of a complex estimator of the plain mean when the observed set is `A ω`. -/
def complexMeanError {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (Q : ComplexMethod fun ω => ↥(A ω)) (x : ι → ℂ) : ℝ :=
  complexSamplingError p (S := fun ω => ↥(A ω)) (fun _ j => (j : ι))
    (fun _ i => (uniformVec ι i : ℂ)) Q x

/-- For any two strict factors, one uniform design has a common positive lower
bound for all real and complex weightings. Two comparison rules beat the
respective factors uniformly on the real and complex unit polydiscs.
The mean and observation sets are the same in both experiments. -/
def SimultaneousMeanSharp : Prop :=
  ∀ c d : ℝ, c < π / 2 → d < 4 / π →
    ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (A : Ω → Finset ι)
      (Q : Method fun ω => ↥(A ω)) (T : ComplexMethod fun ω => ↥(A ω)) (L R C : ℝ),
      IsProbVec (uniformVec Ω) ∧ IsProbVec (uniformVec ι) ∧
      0 < L ∧ 0 ≤ R ∧ 0 ≤ C ∧ max c 0 * R < L ∧ max d 0 * C < L ∧
      (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        samplingError (uniformVec Ω) A (fun _ => uniformVec ι) Q y ≤ R) ∧
      (∀ y : ι → ℂ, (∀ i, ‖y i‖ ≤ 1) → complexMeanError (uniformVec Ω) A T y ≤ C) ∧
      (∀ w : (ω : Ω) → A ω → ℝ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
        L ≤ samplingError (uniformVec Ω) A (fun _ => uniformVec ι) (weighting w) x) ∧
      ∀ w : (ω : Ω) → A ω → ℂ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
        L ≤ complexMeanError (uniformVec Ω) A (complexWeighting w) (fun i => (x i : ℂ))

end WeightedMeans.Statistics.Estimation
