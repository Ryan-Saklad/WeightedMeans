module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSExact
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSOutcomes
import Mathlib.Tactic

@[expose] public section

/-! # Exact minimax prices under simple random sampling

The repeated-outcome bound uses the larger variance coefficient for between-site
and within-site variation. In one direction make all outcomes deterministic.
In the other direction assign every site the same two-point law. Together these
reduce the converse to the two classical minimax problems.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {N m k : ℕ} {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {A : Ω → Finset (Fin N)}

theorem scalar_risk_le {α β V W μ σ : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (h : V + W + μ ^ 2 ≤ 1) (hs : 0 ≤ σ) (hs2 : σ ^ 2 = max α β) :
    (1 / (1 + σ)) ^ 2 * α * V + (1 - 1 / (1 + σ)) ^ 2 * μ ^ 2 +
      (1 / (1 + σ)) ^ 2 * β * W ≤ (σ / (1 + σ)) ^ 2 := by
  have left : α ≤ σ ^ 2 := hs2 ▸ le_max_left α β
  have right : β ≤ σ ^ 2 := hs2 ▸ le_max_right α β
  field_simp
  linarith only [mul_le_mul_of_nonneg_right left hV, mul_le_mul_of_nonneg_right right hW,
    mul_le_mul_of_nonneg_left h (sq_nonneg σ)]

theorem repeated_upper (hN : 1 < N) (hm0 : 0 < m) (hk : 0 < k)
    (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m)
    {σ : ℝ} (hs : 0 ≤ σ)
    (hs2 : σ ^ 2 = max ((N - m : ℝ) / (m * (N - 1 : ℝ))) (1 / ((m : ℝ) * k)))
    (P : Fin N → Measure ℝ) (hP : ∀ i, IsProbabilityMeasure (P i) ∧
      Integrable (fun t => t ^ 2) (P i) ∧ (∫ t, t ^ 2 ∂P i) ≤ 1) :
    outcomeError p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N))
      (weighting (S := fun ω => ↥(A ω) × Fin k) fun _ _ => (1 / (1 + σ)) / ((m : ℝ) * k)) P ≤
      (σ / (1 + σ)) ^ 2 := by
  have prob (i) := (hP i).1
  have int (i) := (hP i).2.1
  obtain ⟨hV, hW, bound⟩ := between_within hN prob int (fun i => (hP i).2.2)
  rw [outcome_decomposition mom hm0 hk prob int, shrunk_risk hp mom]
  exact scalar_risk_le hV hW bound hs hs2

theorem signed_value (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (1 / (n : ℝ)) / (1 + Real.sqrt (1 / (n : ℝ)))) ^ 2 =
      1 / (1 + Real.sqrt n) ^ 2 := by
  have hs : 0 < Real.sqrt n := by positivity
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  field_simp
  ring

theorem repeated_lower (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m) (hk : 0 < k)
    (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m)
    (Q : Method fun ω => ↥(A ω) × Fin k) :
    let σ := Real.sqrt (max ((N - m : ℝ) / (m * (N - 1 : ℝ))) (1 / ((m : ℝ) * k)))
    ∃ P : Fin N → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
      (σ / (1 + σ)) ^ 2 ≤
        outcomeError p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N)) Q P := by
  have : NeZero N := ⟨by omega⟩
  let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
  let β := 1 / ((m : ℝ) * k)
  dsimp only
  rcases le_total β α with left | right
  · let D : Method fun ω => ↥(A ω) := fun ω y => Q ω (fun l => y l.1)
    have hv := Real.sq_sqrt (alpha_nonneg hN hm)
    obtain ⟨x, sign, lower⟩ := exact_lower hN hm hm0 hp mom (Real.sqrt_nonneg _) hv D
    refine ⟨fun i => Measure.dirac (x i), fun i => ⟨inferInstance, dirac_signs (sign i)⟩, ?_⟩
    rw [max_eq_left left, outcomeError_dirac]
    exact lower
  · have pos := Nat.mul_pos hm0 hk
    have cards (ω) : Fintype.card (↥(A ω) × Fin k) = m * k := by
      simp [mom.1]
    obtain ⟨P, prob, support, lower⟩ := weightingRepeatLowerFixed p
      (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N))
      hp (fun _ => isProbVec_uniformVec.sum_eq_one) (m * k) pos cards Q
    refine ⟨fun _ => P, fun _ => ⟨prob, support⟩, ?_⟩
    rw [max_eq_right right]
    unfold β
    rw [← Nat.cast_mul, signed_value _ pos]
    exact lower

end RepeatLower

open RepeatLower

theorem weightingRepeatLowerBalanced : WeightingRepeatLowerBalanced := by
  intro N m k Ω _ p A hN hm0 hm hk hp mom
  have hα := alpha_nonneg hN hm
  have hs := Real.sq_sqrt (hα.trans (le_max_left _ (1 / ((m : ℝ) * k))))
  exact ⟨fun _ hx => exact_upper hN hp mom (Real.sqrt_nonneg _) (Real.sq_sqrt hα) hx,
    exact_lower hN hm hm0 hp mom (Real.sqrt_nonneg _) (Real.sq_sqrt hα),
    repeated_upper hN hm0 hk hp mom (Real.sqrt_nonneg _) hs,
    repeated_lower hN hm hm0 hk hp mom⟩

theorem weightingRepeatLowerSRS : WeightingRepeatLowerSRS := by
  intro N m k hN hm0 hm hk
  have mom := sample_moments hN hm hm0
  exact ⟨mom, weightingRepeatLowerBalanced _ (sample hm) hN hm0 hm hk isProbVec_uniformVec mom⟩

end WeightedMeans.Statistics.Estimation
