module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanBlocksStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSharpStatement

@[expose] public section

/-! # Sharp affine comparison for independent vector observations -/

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Filter MeasureTheory WeightedMeans.Foundations.Probability

/-- On this fixed uniform design, one positive risk bound and one unit
direction work for every positive repetition count. A uniformly Lipschitz
method controls the whole independent moment class. Every affine competitor
fails at a deterministic population consisting only of the two opposite
unit vectors in that direction. -/
def MomentGap (k : ℕ) {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (A : Ω → Finset ι) (c : ℝ) : Prop :=
  let p := uniformVec Ω
  let b := fun _ : Ω => uniformVec ι
  IsProbVec p ∧ IsProbVec (uniformVec ι) ∧
  ∃ (E : ℝ) (e : Score k), 0 < E ∧ ‖e‖ = 1 ∧
    ∀ m : ℕ, 0 < m → ∃ Q : Method k (fun ω => ↥(A ω) × Fin m),
      (∀ ω, LipschitzWith 3 (Q ω)) ∧
      (∀ P ∈ outcomeLaws k {fun _ : ι => 1},
        IntegrableOutcomeLoss k (fun _ j => (j.1 : ι)) b Q P ∧
        outcomeError k p (fun _ j => (j.1 : ι)) b Q P ≤ E) ∧
      ∀ (z : Ω → Score k) (W : (ω : Ω) → ↥(A ω) × Fin m → Score k →ₗ[ℝ] Score k),
        ∃ a : ι → ℝ, (∀ i, |a i| = 1) ∧
          max c 0 * E < outcomeError k p (fun _ j => (j.1 : ι)) b (affineEstimate k z W)
            (fun i => Measure.dirac (a i • e))

/-- A common sequence of finite uniform mean designs makes every
smaller multiplier fail in each fixed positive dimension, even if
each selected unit is sampled an arbitrary positive number of times. -/
def SharpMoments : Prop :=
  ∃ (Ω ι : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Fintype (ι n))
    (A : ∀ n, Ω n → Finset (ι n)),
    ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 1 / efficiency k →
      ∀ᶠ n : ℕ in atTop, MomentGap k (A n) c

end WeightedMeans.Statistics.Estimation.EuclideanMean
