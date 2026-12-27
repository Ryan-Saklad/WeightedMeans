module

public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # Minimax lower bounds with expected sampling budgets

The draw is independent of the unknown population. Its constraints concern only
the expected number of sites and the expected number of slots, so the sizes,
labels and repetition counts may vary arbitrarily across draws.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


/-- The fixed-size minimax floor for exact data is still a lower bound if only the
expected number of distinct sites is constrained. -/
def WeightingRepeatLowerExpectedExact : Prop :=
  ∀ {N m : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
    1 < N → 0 < m → m ≤ N → IsProbVec p → expectation p (fun ω => ((A ω).card : ℝ)) ≤ m →
      let v := Real.sqrt ((N - m : ℝ) / (m * (N - 1 : ℝ)))
      ∀ Q : Method fun ω => ↥(A ω), ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
        (v / (1 + v)) ^ 2 ≤ samplingError p A (fun _ => uniformVec (Fin N)) Q x

/-- The two budgets may be shared unevenly among draws and sites. Each draw specifies
a list of sites with arbitrary repeats. The matching upper bound for a sample of size
`m` with `k` independent readings at each site is in `WeightingRepeatLowerSRS`. -/
def WeightingRepeatLowerExpectedReadings : Prop :=
  ∀ {N m k : ℕ} {Ω : Type*} {S : Ω → Type*} [Fintype Ω] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → Fin N), 1 < N → 0 < m → m ≤ N → 0 < k →
      IsProbVec p → expectation p (fun ω => ((univ.image (J ω)).card : ℝ)) ≤ m →
      expectation p (fun ω => (Fintype.card (S ω) : ℝ)) ≤ (m : ℝ) * k →
      let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
      let σ := Real.sqrt (max α (1 / ((m : ℝ) * k)))
      ∀ Q : Method S, ∃ P : Fin N → Measure ℝ,
        (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
        (σ / (1 + σ)) ^ 2 ≤ outcomeError p J (fun _ => uniformVec (Fin N)) Q P

end WeightedMeans.Statistics.Estimation
