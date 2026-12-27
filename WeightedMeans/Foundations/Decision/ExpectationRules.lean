module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Coupling

@[expose] public section

/-! # Rules for means on finite sets

The mean of `f` under the weights `w` is `expectation w f = ∑ a, w a * f a`.

* Only the points whose weight is not zero count (`expectation_congr_support`,
  `expectation_mono_support`).
* The order of two means can be exchanged (`expectation_comm`).
* The mean absolute value is at most the root of the mean square (`expectation_abs_le_sqrt`).
* A function with values between `0` and `1` has variance at most `1 / 4` (`variance_le_quarter`).
* A nonnegative function with a small mean is small with a high probability: Markov's inequality
  (`mul_eventMass_le_expectation`, `one_sub_le_eventMass`).
-/

namespace WeightedMeans.Foundations.Decision

open Finset
open WeightedMeans.Foundations.Probability

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Two functions that agree wherever the weight is not zero have the same mean. -/
theorem expectation_congr_support {w f g : α → ℝ} (h : ∀ a, w a ≠ 0 → f a = g a) :
    expectation w f = expectation w g :=
  sum_congr rfl fun a _ => by
    rcases eq_or_ne (w a) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · rw [h a h0]

/-- If one function is at most another one wherever the weight is not zero, so is its mean. -/
theorem expectation_mono_support {w f g : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a, w a ≠ 0 → f a ≤ g a) : expectation w f ≤ expectation w g :=
  sum_le_sum fun a _ => by
    rcases eq_or_ne (w a) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (h a h0) (hw a)

/-- The order of two means can be exchanged. -/
theorem expectation_comm (p : α → ℝ) (q : β → ℝ) (f : α → β → ℝ) :
    expectation p (fun a => expectation q (f a)) =
      expectation q fun b => expectation p fun a => f a b := by
  simp only [expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => mul_left_comm _ _ _

/-- The mean absolute value is at most the root of the mean square. -/
theorem expectation_abs_le_sqrt {w : α → ℝ} (hw : IsProbVec w) (f : α → ℝ) :
    expectation w (fun a => |f a|) ≤ √(expectation w fun a => f a ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have := variance_nonneg hw.nonneg fun a => |f a|
  rw [variance_eq_sub hw.sum_eq_one] at this
  simp only [sq_abs] at this
  linarith

/-- A function with values between `0` and `1` has variance at most `1 / 4`. -/
theorem variance_le_quarter {w f : α → ℝ} (hw : IsProbVec w) (hf : ∀ a, f a ∈ Set.Icc 0 1) :
    variance w f ≤ 1 / 4 := by
  refine (variance_le_sq_of_spread hw (K := 1 / 2) fun a b => ?_).trans_eq (by norm_num)
  rw [abs_sub_le_iff]
  constructor <;> linarith [(hf a).1, (hf a).2, (hf b).1, (hf b).2]

/-- **Markov's inequality.** If a nonnegative function is at least `c` on an event, then its mean is
at least `c` times the mass of the event. -/
theorem mul_eventMass_le_expectation {w f : α → ℝ} (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a) {c : ℝ}
    {s : Set α} (low : ∀ a ∈ s, c ≤ f a) : c * eventMass w s ≤ expectation w f := by
  classical
  rw [eventMass_def, mul_sum]
  refine sum_le_sum fun a _ => ?_
  split_ifs with ha
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (low a ha) (hw a)
  · rw [mul_zero]
    exact mul_nonneg (hw a) (hf a)

/-- **Markov's inequality for the event that nothing goes wrong.** If the mean of a nonnegative
function is at most `δ * ε`, then the function is at most `ε` with probability at least `1 - δ`. -/
theorem one_sub_le_eventMass {w f : α → ℝ} (hw : IsProbVec w) (hf : ∀ a, 0 ≤ f a) {ε δ : ℝ}
    (hε : 0 < ε) (mean : expectation w f ≤ δ * ε) : 1 - δ ≤ eventMass w {a | f a ≤ ε} := by
  have large : ε * eventMass w {a | f a ≤ ε}ᶜ ≤ expectation w f :=
    mul_eventMass_le_expectation hw.nonneg hf fun a ha => (not_le.1 ha).le
  rw [eventMass_compl_eq hw] at large
  have := le_of_mul_le_mul_right ((mul_comm _ _).trans_le (large.trans mean)) hε
  linarith

end WeightedMeans.Foundations.Decision
