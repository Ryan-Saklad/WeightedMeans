module

public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # Sharpness of a bound from repetition frequencies

The drawing plan may assign a label `t` to a sample, then read every selected unit
`k t` times. The frequency `a t` is the unconditional probability of a given unit being
selected in a draw with that label. Labels need not have distinct counts.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


/-- A uniform separation. Even the best arbitrary estimator of independent readings cannot
achieve `C` times the risk bound of one fixed weighted rule for exact observations. -/
def RepeatCounterexample {Ω : Type*} [Fintype Ω] {N : ℕ}
    (p : Ω → ℝ) (A : Ω → Finset (Fin N)) (K : Ω → ℕ) (C : ℝ) : Prop :=
  ∃ E L : ℝ, C * E < L ∧
    (∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
      samplingError p A (fun _ => uniformVec (Fin N)) (weighting w) x ≤ E) ∧
    ∀ Q : Method fun ω => ↥(A ω) × Fin (K ω),
      ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P {1, -1} = 1 ∧
        L ≤ outcomeError p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N)) Q (fun _ => P)

/-- Exact prescribed frequencies, including real frequencies and the no-omission case.
A coefficient with a zero denominator is handled explicitly. -/
def WeightingRepeatLowerProfile : Prop :=
  ∀ {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ] (a : τ → ℝ) (k : τ → ℕ) (C : ℝ),
    (∀ t, 0 ≤ a t) → (∑ t, a t) ≤ 1 → (∀ t, 0 < k t) →
      (C < 1 ∨ (∃ t, 0 < a t ∧ C * k t ≤ 1) ∨ 1 - ∑ t, a t < ∑ t, a t / (C * k t - 1)) →
      ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ)
        (A : Ω → Finset (Fin N)) (label : Ω → τ), IsProbVec p ∧
          (∀ (i : Fin N) (t : τ),
            expectation p (fun ω => if label ω = t ∧ i ∈ A ω then 1 else 0) = a t) ∧
          RepeatCounterexample p A (fun ω => k (label ω)) C

/-- Every smaller factor fails at the specified inclusion probability itself. -/
def WeightingRepeatLower : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∀ C < max 1 (1 / (k * (1 - ρ))),
    ∃ (Ω : Type) (_ : Fintype Ω) (N : ℕ) (_ : 0 < N) (p : Ω → ℝ)
      (A : Ω → Finset (Fin N)), IsProbVec p ∧
        (∀ i : Fin N, expectation p (fun ω => if i ∈ A ω then 1 else 0) = ρ) ∧
        RepeatCounterexample p A (fun _ => k) C

end WeightedMeans.Statistics.Estimation
