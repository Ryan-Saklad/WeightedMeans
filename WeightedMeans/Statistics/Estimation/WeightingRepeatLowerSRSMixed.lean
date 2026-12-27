module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSScore
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerMixture
import Mathlib.Tactic

@[expose] public section

/-! # A signed population on which the comparison term is nonnegative

The score is averaged over the ancillary draw before applying the first-crossing test.
Only fixed sample size and a lower bound on each sample coefficient enter this step.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {N m : ℕ} {Ω : Type*} [Fintype Ω] {A : Ω → Finset (Fin N)}

theorem average_partial_mean (p : Ω → ℝ) (hA : ∀ ω, (A ω).card = m)
    (f : Ω → (Fin N → Bool) → ℝ)
    (inv : ∀ ω i, i ∉ A ω → ∀ z, f ω (toggle i z) = f ω z) (x : ℝ) :
    response (fun z => expectation p fun ω => partialTotal (A ω) z * f ω z) x =
      response (fun z => total z * expectation p (fun ω => f ω z)) x -
      (N - m : ℝ) * x * response (fun z => expectation p fun ω => f ω z) x := by
  have part (ω) := partial_mean x (A ω) (f ω) (inv ω)
  simp only [response, hA] at part
  unfold response
  rw [← expectation_comm p (mass x) (fun ω z => partialTotal (A ω) z * f ω z)]
  simp only [part, expectation_sub, expectation_const_mul]
  rw [expectation_comm p (mass x) (fun ω z => total z * f ω z), expectation_comm p (mass x) f]
  simp only [expectation_const_mul]

theorem signed_derivative {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∀ d, HasDerivAt g d x →
      0 ≤ a * ((1 - x ^ 2) * d) - b * x * g x := by
  rcases ha.eq_or_lt with zero | pos
  · exact ⟨0, by norm_num, fun _ _ => by simp [← zero]⟩
  obtain ⟨x, hx, h⟩ := exists_nonnegative_score (div_nonneg hb pos.le) hg
  refine ⟨x, hx, fun d hd => ?_⟩
  have term := mul_nonneg pos.le (h d hd)
  rw [mul_sub, ← mul_assoc a _ (g x), ← mul_assoc a _ x, mul_div_cancel₀ _ pos.ne'] at term
  exact term

theorem comparison_sign (p : Ω → ℝ) (hA : ∀ ω, (A ω).card = m)
    (f : Ω → (Fin N → Bool) → ℝ)
    (inv : ∀ ω i, i ∉ A ω → ∀ z, f ω (toggle i z) = f ω z)
    {u v : ℝ} (ha : v ≤ u) (hb : m * u ≤ N * v) :
    ∃ z : Fin N → Bool,
      0 ≤ expectation p fun ω => (u * partialTotal (A ω) z - v * total z) * f ω z := by
  let g (z) := expectation p fun ω => f ω z
  let h (z) := expectation p fun ω => (u * partialTotal (A ω) z - v * total z) * f ω z
  have cont : Continuous (response g) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (response_derivative g x).choose_spec.1.continuousAt
  obtain ⟨x, hx, nonneg⟩ := signed_derivative cont (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  obtain ⟨d, hd, score⟩ := response_derivative g x
  rw [Fintype.card_fin] at score
  have expand (z) : h z = u * expectation p (fun ω => partialTotal (A ω) z * f ω z) -
      v * (total z * g z) := by
    simp only [h, sub_mul, mul_assoc, expectation_sub, expectation_const_mul, g]
  have mean : 0 ≤ response h x := by
    refine (nonneg d hd).trans_eq ?_
    rw [score]
    have part := average_partial_mean p hA f inv x
    unfold response at part ⊢
    rw [funext expand, expectation_sub, expectation_const_mul, expectation_const_mul]
    rw [part]
    unfold g
    ring
  change ∃ z, 0 ≤ h z
  by_contra! none
  have strict := strict_mixture (mass_isProbVec hx) none
  rw [expectation_const_of_sum (mass_normalized x)] at strict
  exact mean.not_gt strict

end RepeatLower

end WeightedMeans.Statistics.Estimation
