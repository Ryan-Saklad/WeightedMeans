module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerDesignScalar
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerDesignSigns
import Mathlib.Tactic

@[expose] public section

/-! # A lower bound for designs with a random number of observations

This implements a common signed-mean comparison for exact observation of a random
subset. The first-crossing argument of Hodges and Lehmann (1951, Problem 5) supplies
one adverse mean after averaging over the design. Each subset contributes its own
coefficient and a common supporting line in its cardinality.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {N : ℕ}

/-- Use the same two score multipliers on every draw, but adjust the statistic to the
number of observed sites. -/
theorem size_score {U m v a b : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 < b)
    (hA : U - v = a) (hB : 1 - m * U = b)
    (bal : m * (U - v) ^ 2 + (1 - m * v) * v = b ^ 2)
    (hv : N * v = 1) (A : Finset (Fin N))
    (Q : (Fin N → Bool) → ℝ)
    (inv : ∀ i ∉ A, ∀ z, Q (toggle i z) = Q z) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ d, HasDerivAt g d x ∧
      (a + b) * b ^ 2 + b * U ^ 2 * (m - A.card) +
        2 * (a * ((1 - x ^ 2) * d) - b * x * g x) ≤
          (a + b) * response (fun z => (Q z - v * total z) ^ 2) x := by
  obtain ⟨u, w, ua, ub, lower⟩ := support_line hU ha hb hA hB bal (Nat.cast_nonneg A.card)
  let f (z) := Q z - u * partialTotal A z
  let S := (A.card * (u - v) ^ 2 + (1 - A.card * v) * v)
  let T := (1 - A.card * u) ^ 2
  let δ := (S - T) / 2
  let g (x : ℝ) := (a + b) * w * response f x + δ * x
  have obs (i) (hi : i ∉ A) (z) : f (toggle i z) = f z := by
    simp only [f, inv i hi, partial_stable hi]
  have deriv (x : ℝ) (d : ℝ) (hd : HasDerivAt (response f) d x) :
      HasDerivAt g ((a + b) * w * d + δ * 1) x :=
    (hd.const_mul _).add ((hasDerivAt_id' x).const_mul _)
  have cont : Continuous g := continuous_iff_continuousAt.mpr fun x =>
    (deriv x _ (response_derivative f x).choose_spec.1).continuousAt
  refine ⟨g, cont, fun x hx => ?_⟩
  obtain ⟨d, hd, mix⟩ := sign_mixed A x u v hv f obs
  refine ⟨_, deriv x d hd, ?_⟩
  have loss : response (fun z => (u * partialTotal A z - v * total z) ^ 2 +
        2 * ((u * partialTotal A z - v * total z) * f z)) x ≤
      response (fun z => (Q z - v * total z) ^ 2) x := by
    refine expectation_mono (mass_isProbVec hx).nonneg fun z => ?_
    unfold f
    linarith only [sq_nonneg (Q z - u * partialTotal A z)]
  have scaled := mul_le_mul_of_nonneg_left loss (add_nonneg ha hb.le)
  have ref := sign_risk A x u v hv
  rw [ua, ub] at mix
  unfold response at ref mix scaled ⊢
  rw [expectation_add, expectation_const_mul, ref, mix] at scaled
  unfold g δ T S response
  linarith only [scaled, lower]

variable {Ω : Type*} [Fintype Ω]

theorem random_size_floor {U m v a b : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 < b)
    (hA : U - v = a) (hB : 1 - m * U = b)
    (bal : m * (U - v) ^ 2 + (1 - m * v) * v = b ^ 2)
    (hv : N * v = 1) {p : Ω → ℝ} (hp : IsProbVec p) (A : Ω → Finset (Fin N))
    (budget : expectation p (fun ω => ((A ω).card : ℝ)) ≤ m)
    (Q : Ω → (Fin N → Bool) → ℝ)
    (inv : ∀ ω i, i ∉ A ω → ∀ z, Q ω (toggle i z) = Q ω z) :
    ∃ z : Fin N → Bool, b ^ 2 ≤ expectation p fun ω => (Q ω z - v * total z) ^ 2 := by
  choose g cont each using fun ω => size_score hU ha hb hA hB bal hv (A ω) (Q ω) (inv ω)
  let G (x) := expectation p fun ω => g ω x
  have hG : Continuous G := continuous_finsetSum _ fun ω _ => continuous_const.mul (cont ω)
  obtain ⟨x, hx, nonneg⟩ := signed_derivative hG ha hb.le
  choose d hd lower using fun ω => each ω x hx
  have deriv : HasDerivAt G (expectation p d) x := by
    have one (ω) (_ : ω ∈ univ) : HasDerivAt (fun t => p ω * g ω t) (p ω * d ω) x :=
      (hd ω).const_mul _
    exact HasDerivAt.fun_sum one
  let L (ω) (z : Fin N → Bool) := (Q ω z - v * total z) ^ 2
  have compare := expectation_mono hp.nonneg lower
  have base : b ^ 2 ≤ expectation (mass x) (fun z => expectation p (fun ω => L ω z)) := by
    rw [← expectation_comm p (mass x) L]
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos ha hb)
    have gap := mul_nonneg (mul_nonneg hb.le (sq_nonneg U)) (sub_nonneg.mpr budget)
    have term := nonneg _ deriv
    simp only [expectation_add, expectation_const_mul, expectation_sub,
      expectation_const_of_sum hp.sum_eq_one] at compare
    unfold response at compare
    unfold L
    unfold G at term
    linarith only [gap, term, compare]
  by_contra! fail
  have strict := strict_mixture (mass_isProbVec hx) fail
  rw [expectation_const_of_sum (mass_normalized x)] at strict
  exact base.not_gt strict

end RepeatLower

end WeightedMeans.Statistics.Estimation
