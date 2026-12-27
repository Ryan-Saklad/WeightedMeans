module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanStatement
public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # One weighting for every Euclidean dimension -/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v

/-- A lower bound for each positive semidefinite matrix. Only populations
with exactly its diagonal as squared lengths are needed. The bound is phrased
in terms of an upper bound on risk because there need be no maximizer. -/
def FixedCovarianceBound : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ), IsProbVec p →
    ∀ M : Matrix ι ι ℝ, M.PosSemidef →
    ∀ k : ℕ, 0 < k → ∀ (Q : Method k fun ω => ↥(A ω)) (R : ℝ),
      (∀ x : ι → Score k, (∀ i, ‖x i‖ ^ 2 = M i i) → error k p A b Q x ≤ R) →
      efficiency k * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤ R

/-- The scalar weights can be chosen before the dimension, the competing
method and its risk bound. No regularity is required of the competing method. -/
def SimultaneousComparison : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
    IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ k : ℕ, 0 < k →
      ∀ (Q : Method k fun ω => ↥(A ω)) (R : ℝ),
        (∀ x ∈ feasible k D, error k p A b Q x ≤ R) →
        ∀ x ∈ feasible k D, efficiency k * error k p A b (weighting k w) x ≤ R

end WeightedMeans.Statistics.Estimation.EuclideanMean
