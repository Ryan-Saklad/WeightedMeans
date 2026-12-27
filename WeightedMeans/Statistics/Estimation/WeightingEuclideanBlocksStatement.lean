module

public import WeightedMeans.Statistics.Estimation.WeightingBlocksStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRiskStatement

@[expose] public section

/-! # Vector estimation from independent outcome blocks

The design and its real target coefficients are the same as for scalar
block observations. Each distinct unit returns a full vector with its
own joint second-moment cap. Correlations inside a vector are arbitrary.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal

universe u v

/-- The mean of the population means in a block of distinct units. -/
def blockMeans (k : ℕ) {ι : Type v} {N : ℕ} (P : ι × Fin N → Measure (Score k)) (i : ι) :
    Score k :=
  ∑ j, uniformVec (Fin N) j • means k P (i, j)

/-- Apply a method to the empirical means of the observed blocks. The
method uses repetition r at every observed unit. -/
def blockEstimate (k : ℕ) {Ω : Type u} {ι : Type v} (A : Ω → Finset ι) (N : ℕ)
    {m : ℕ} (r : Fin m) (Q : Method k fun ω => ↥(A ω)) :
    Method k fun ω => ↥(blockDraw N (A ω)) × Fin m :=
  fun ω y => Q ω (fun i => ∑ j, uniformVec (Fin N) j • y (blockSlot i j, r))

/-- Uniform Lipschitz dependence on the observed vectors suffices to
transfer risk bounds to arbitrary independent outcome laws. The price
depends on the number of sampled blocks and their size, with no factor
for the dimension or the number of observations per unit. -/
def BlockAverageRiskBound : Prop :=
  ∀ (k : ℕ) {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (Q : Method k fun ω => ↥(A ω)) (L : ℝ≥0), IsProbVec p →
    (∀ ω, LipschitzWith L (Q ω)) → ∀ (N m : ℕ) (r : Fin m), 0 < N →
    ∀ a : ℝ, 0 < a → ∀ P : ι × Fin N → Measure (Score k), P ∈ outcomeLaws k {fun _ => 1} →
    (∀ i, ‖blockMeans k P i‖ ≤ 1) ∧
    IntegrableOutcomeLoss k (fun _ j => (j.1 : ι × Fin N))
      (blockTarget N b) (blockEstimate k A N r Q) P ∧
    outcomeError k p (fun _ j => (j.1 : ι × Fin N))
      (blockTarget N b) (blockEstimate k A N r Q) P ≤
      (1 + a) * error k p A b Q (blockMeans k P) +
        (1 + a⁻¹) * (L : ℝ) ^ 2 * (expectation p fun ω => ((A ω).card : ℝ)) / N

end WeightedMeans.Statistics.Estimation.EuclideanMean
