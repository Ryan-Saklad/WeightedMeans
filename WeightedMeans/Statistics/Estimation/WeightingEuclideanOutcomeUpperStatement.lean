module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanOutcomesStatement
public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # One weighting for independent vector outcomes in all dimensions -/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open WeightedMeans.Foundations.Probability

universe u v w

/-- Competitors need only meet a bound on finite laws supported on spheres.
The weighting then satisfies the corresponding comparison on all independent
outcomes whose second moments have a common upper bound in `D`. Independent
draws are used even for repeated occurrences of the same population index. -/
def SimultaneousOutcomeComparison : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
    IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ w : (ω : Ω) → S ω → ℝ, ∀ k : ℕ, 0 < k → ∀ (Q : Method k S) (R : ℝ),
      (∀ P ∈ finiteSphereLaws k D, outcomeError k p J b Q P ≤ R) →
      ∀ P ∈ outcomeLaws k D, efficiency k * outcomeError k p J b (weighting k w) P ≤ R

end WeightedMeans.Statistics.Estimation.EuclideanMean
