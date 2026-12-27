module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanStatement
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-! # A common sequence of hard mean designs for every fixed dimension

The observed population values are whole Euclidean vectors. A rule can use
the draw and all the observed vectors. Each competing affine rule can choose
an independent offset and an arbitrary real linear map per observed unit.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Filter WeightedMeans.Foundations.Probability

/-- One sequence of uniform sampling designs makes every smaller comparison
factor fail in each fixed positive dimension. A single direction suffices
for all sign witnesses at a given size and dimension. The nonlinear rule
has to be Lipschitz and control risk on the whole product of Euclidean balls. -/
def Sharp : Prop :=
  ∃ (Ω ι : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Fintype (ι n))
    (A : ∀ n, Ω n → Finset (ι n)),
    ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 1 / efficiency k →
      ∀ᶠ n : ℕ in atTop,
        let p := uniformVec (Ω n)
        let b := fun _ : Ω n => uniformVec (ι n)
        IsProbVec p ∧ IsProbVec (uniformVec (ι n)) ∧
        ∃ (Q : Method k fun ω => ↥(A n ω)) (B : ℝ) (e : Score k),
          0 < B ∧ ‖e‖ = 1 ∧ (∀ ω, LipschitzWith 3 (Q ω)) ∧
          (∀ x : ι n → Score k, (∀ u, ‖x u‖ ≤ 1) → error k p (A n) b Q x ≤ B) ∧
          ∀ (z : Ω n → Score k) (W : (ω : Ω n) → A n ω → Score k →ₗ[ℝ] Score k),
            ∃ a : ι n → ℝ, (∀ u, |a u| = 1) ∧
              max c 0 * B < error k p (A n) b (affineEstimate k z W) (fun u => a u • e)

end WeightedMeans.Statistics.Estimation.EuclideanMean
