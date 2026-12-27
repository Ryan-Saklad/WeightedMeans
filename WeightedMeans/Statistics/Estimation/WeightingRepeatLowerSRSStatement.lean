module

public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-! # Exact minimax risks of finite-population sampling with repeated outcomes

Simple random sampling is the first example. Only the sample size and the first two
moments of the exact sample mean enter the argument.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


/-- Every exact sample mean has the first two moments of simple random sampling. -/
def RepeatSamplingMoments {N : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (A : Ω → Finset (Fin N)) (m : ℕ) : Prop :=
  (∀ ω, (A ω).card = m) ∧ ∀ x : Fin N → ℝ,
    let μ := expectation (uniformVec _) x
    let Y := fun ω => ∑ i : ↥(A ω), 1 / (m : ℝ) * x i
    expectation p Y = μ ∧
    expectation p (fun ω => (Y ω - μ) ^ 2) =
      (N - m : ℝ) / (m * (N - 1 : ℝ)) *
        (expectation (uniformVec _) (fun i => x i ^ 2) - μ ^ 2)

/-- Upper bounds by explicit linear rules and matching lower bounds against all methods.
The upper bound allows a unit second moment. The lower bound requires only signs. -/
def RepeatPopulationRates {N : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (A : Ω → Finset (Fin N)) (m k : ℕ) : Prop :=
  let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
  let β := 1 / ((m : ℝ) * k)
  let v := Real.sqrt α
  let σ := Real.sqrt (max α β)
  let b := fun (_ : Ω) => uniformVec (Fin N)
  let J : (ω : Ω) → ↥(A ω) × Fin k → Fin N := fun _ l => l.1
  (∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
    samplingError p A b (weighting fun _ _ => (1 / (1 + v)) / m) x ≤ (v / (1 + v)) ^ 2) ∧
  (∀ Q : Method fun ω => ↥(A ω), ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
    (v / (1 + v)) ^ 2 ≤ samplingError p A b Q x) ∧
  (∀ P : Fin N → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧
      Integrable (fun t => t ^ 2) (P i) ∧ (∫ t, t ^ 2 ∂P i) ≤ 1) →
    outcomeError p J b (weighting fun _ _ => (1 / (1 + σ)) / ((m : ℝ) * k)) P ≤
      (σ / (1 + σ)) ^ 2) ∧
  (∀ Q : Method fun ω => ↥(A ω) × Fin k,
    ∃ P : Fin N → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
      (σ / (1 + σ)) ^ 2 ≤ outcomeError p J b Q P)

/-- Matching the moments is enough, without any assumption on the rest of the drawing law. -/
def WeightingRepeatLowerBalanced : Prop :=
  ∀ {N m k : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
    1 < N → 0 < m → m ≤ N → 0 < k → IsProbVec p → RepeatSamplingMoments p A m →
      RepeatPopulationRates p A m k

/-- Exact finite-sample risks for simple random sampling of `m` of `N` sites. -/
def WeightingRepeatLowerSRS : Prop :=
  ∀ {N m k : ℕ}, 1 < N → 0 < m → ∀ hm : m ≤ N, 0 < k →
    let A := fun ω : Equiv.Perm (Fin N) => (univ.map (Fin.castLEEmb hm)).map ω.symm.toEmbedding
    RepeatSamplingMoments (uniformVec _) A m ∧ RepeatPopulationRates (uniformVec _) A m k

end WeightedMeans.Statistics.Estimation
