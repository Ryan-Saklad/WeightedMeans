module

public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # Diagonal certificates for the covariance relaxation

For a fixed weighting, the covariance calculation has an attained worst
case and a matching diagonal majorant. With repeated independent outcomes,
the first moments use sums of weights and the noise uses sums of their
squares. The certificate bounds the actual risk. Its price equals the
covariance relaxation, which can exceed that risk.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

section Definitions

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w}

/-- Mean outer product of the residual coefficient vector in one draw. -/
def residualGram [Fintype Ω] (p : Ω → ℝ) (r : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  ∑ ω, p ω • vecMulVec (r ω) (r ω)

/-- Combine the weights of all observations of each number before subtracting
its target coefficient. -/
def outcomeResidual [DecidableEq ι] [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (w : (ω : Ω) → S ω → ℝ) (ω : Ω) (i : ι) : ℝ :=
  (∑ l, if J ω l = i then w ω l else 0) - b ω i

/-- The signal and noise cost of a single row with per-slot variance caps.
Combine weights for the signal part, but pay for each slot separately. -/
def slotCost {L : Type*} [Fintype L] [Fintype ι] [DecidableEq ι]
    (j : L → ι) (b : ι → ℝ) (a w : L → ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  let r := fun i => (∑ k, if j k = i then w k else 0) - b i
  r ⬝ᵥ M *ᵥ r + ∑ k, w k ^ 2 * a k

/-- The best linear prediction cost for a single row at the variance caps. -/
def slotLinearResidual {L : Type*} [Fintype L] [Fintype ι] [DecidableEq ι]
    (j : L → ι) (b : ι → ℝ) (a : L → ℝ) (M : Matrix ι ι ℝ) : ℝ :=
  ⨅ w : L → ℝ, slotCost j b a w M

/-- The cost of independent noise is the mean of a sum of squares. -/
def outcomeLoad [Fintype Ω] [DecidableEq ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (w : (ω : Ω) → S ω → ℝ) (i : ι) : ℝ :=
  expectation p fun ω => ∑ l, if J ω l = i then w ω l ^ 2 else 0

variable [Fintype Ω] [DecidableEq ι]

/-- The prices dominate both the independent noise costs and the residual
matrix in the positive semidefinite order. -/
def IsWeightCertificate (p : Ω → ℝ) (r : Ω → ι → ℝ) (n l : ι → ℝ) : Prop :=
  n ≤ l ∧ (diagonal l - residualGram p r).PosSemidef

/-- An attained saddle point. The list d maximizes the price over D and
every other certificate costs at least as much on that same list. -/
def IsOptimalWeightCertificate [Fintype ι] (D : Set (ι → ℝ)) (p : Ω → ℝ)
    (r : Ω → ι → ℝ) (n l d : ι → ℝ) : Prop :=
  IsWeightCertificate p r n l ∧ d ∈ D ∧
    (∀ a ∈ D, l ⬝ᵥ a ≤ l ⬝ᵥ d) ∧
    ∀ k, IsWeightCertificate p r n k → l ⬝ᵥ d ≤ k ⬝ᵥ d

end Definitions

/-- With exact observations the smallest diagonal guarantee for any fixed
weights is the maximum covariance payoff with diagonal in D. -/
def WeightingCertificate : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b W : Ω → ι → ℝ) (D : Set (ι → ℝ)),
    IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
    let r := fun ω => (A ω : Set ι).indicator (W ω) - b ω
    ∃ (M : Matrix ι ι ℝ) (l : ι → ℝ), M.PosSemidef ∧
      IsOptimalWeightCertificate D p r 0 l M.diag ∧
      (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) = l ⬝ᵥ M.diag ∧
      (∀ N : Matrix ι ι ℝ, N.PosSemidef → N.diag ∈ D →
        (expectation p fun ω => r ω ⬝ᵥ N *ᵥ r ω) ≤ l ⬝ᵥ M.diag) ∧
      ∀ x ∈ squaresIn D,
        samplingError p A b (weighting fun ω j => W ω j) x ≤ l ⬝ᵥ M.diag

/-- For fixed weights on independent outcomes the smallest diagonal guarantee
equals the maximum covariance payoff with any independent noise variances
that bring the second moments into D. -/
def WeightingOutcomeCertificate : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (w : (ω : Ω) → S ω → ℝ) (D : Set (ι → ℝ)),
    IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
    let r := outcomeResidual J b w
    let n := outcomeLoad p J w
    let cost := fun (M : Matrix ι ι ℝ) (d : ι → ℝ) =>
      (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) + n ⬝ᵥ (d - M.diag)
    ∃ (M : Matrix ι ι ℝ) (d l : ι → ℝ), M.PosSemidef ∧ M.diag ≤ d ∧
      IsOptimalWeightCertificate D p r n l d ∧ cost M d = l ⬝ᵥ d ∧
      (∀ N : Matrix ι ι ℝ, N.PosSemidef → ∀ a ∈ D, N.diag ≤ a → cost N a ≤ l ⬝ᵥ d) ∧
      ∀ P : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) →
        ∀ a ∈ D, (∀ i, ∫ t, t ^ 2 ∂P i ≤ a i) → outcomeError p J b (weighting w) P ≤ l ⬝ᵥ d

/-- Simultaneously optimize exact-observation weights and certificates. The
same covariance attains the largest mean linear residual and exposes the
least guarantee, even among all other weights. -/
def WeightingProgram : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
    IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
    let r := fun (W : Ω → ι → ℝ) ω => (A ω : Set ι).indicator (W ω) - b ω
    let R := fun M => expectation p fun ω => linearResidual M (A ω) (b ω)
    ∃ (W : Ω → ι → ℝ) (M : Matrix ι ι ℝ) (l : ι → ℝ), M.PosSemidef ∧
      IsOptimalWeightCertificate D p (r W) 0 l M.diag ∧ R M = l ⬝ᵥ M.diag ∧
      (∀ N : Matrix ι ι ℝ, N.PosSemidef → N.diag ∈ D → R N ≤ l ⬝ᵥ M.diag) ∧
      ∀ W' k, IsWeightCertificate p (r W') 0 k → l ⬝ᵥ M.diag ≤ k ⬝ᵥ M.diag

/-- Simultaneously optimize weights on independent observations and their
certificates. One feasible pair attains the worst covariance payoff and no
alternative weights lower the payoff on that pair. -/
def WeightingOutcomeProgram : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
    let r := outcomeResidual J b
    let n := outcomeLoad p J
    let cost := fun w (M : Matrix ι ι ℝ) (d : ι → ℝ) =>
      (expectation p fun ω => r w ω ⬝ᵥ M *ᵥ r w ω) + n w ⬝ᵥ (d - M.diag)
    ∃ (w : (ω : Ω) → S ω → ℝ) (M : Matrix ι ι ℝ) (d l : ι → ℝ),
      M.PosSemidef ∧ M.diag ≤ d ∧ IsOptimalWeightCertificate D p (r w) (n w) l d ∧
      cost w M d = l ⬝ᵥ d ∧ (∀ w', l ⬝ᵥ d ≤ cost w' M d) ∧
      (∀ N : Matrix ι ι ℝ, N.PosSemidef → ∀ a ∈ D, N.diag ≤ a → cost w N a ≤ l ⬝ᵥ d) ∧
      ∀ w' k, IsWeightCertificate p (r w') (n w') k → l ⬝ᵥ d ≤ k ⬝ᵥ d

end WeightedMeans.Statistics.Estimation
