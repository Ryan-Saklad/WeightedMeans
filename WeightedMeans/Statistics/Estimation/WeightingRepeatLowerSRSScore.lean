module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerBernoulli
public import WeightedMeans.Foundations.Decision.ExpectationRules
import Mathlib.Tactic

@[expose] public section

/-! # The score of an observed part of a signed population

Under a common signed mean, an unobserved coordinate contributes zero to the
centered score of any sample statistic. We prove this by flipping that coordinate.
This yields the comparison term in the finite-population lower bound without
introducing a continuous prior on the unknown mean.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {N : ℕ}

/-- Flip one population sign. -/
def toggle (i : Fin N) (z : Fin N → Bool) (j : Fin N) : Bool :=
  if j = i then !(z i) else z j

theorem toggle_twice (i : Fin N) : Function.Involutive (toggle i) := by
  intro z
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem unseen_mean (x : ℝ) (i : Fin N) (f : (Fin N → Bool) → ℝ)
    (invariant : ∀ z, f (toggle i z) = f z) :
    response (fun z => (boolSign (z i) : ℝ) * f z) x = x * response f x := by
  let g (z : Fin N → Bool) := mass x z * (((boolSign (z i) : ℝ) - x) * f z)
  let p := bernoulliVec ((1 + x) / 2)
  let r (z : Fin N → Bool) := ∏ j ∈ univ.erase i, p (z j)
  have stable (z : Fin N → Bool) : r (toggle i z) = r z := by
    exact prod_congr rfl fun j hj => by rw [toggle, ite_eq_right (mem_erase.mp hj).1]
  have factored (z : Fin N → Bool) : mass x z = r z * p (z i) :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  have flipped (z : Fin N → Bool) : g (toggle i z) = -g z := by
    unfold g
    rw [invariant, factored, factored, stable, show toggle i z i = !(z i) by simp [toggle]]
    cases h : z i <;> simp [p, bernoulliVec] <;> ring
  have h := Equiv.sum_comp (toggle_twice i).toPerm g
  change (∑ z, g (toggle i z)) = ∑ z, g z at h
  simp only [flipped, sum_neg_distrib] at h
  have hz : expectation (mass x) (fun z => ((boolSign (z i) : ℝ) - x) * f z) = 0 := by
    change ∑ z, g z = 0
    linarith only [h]
  simp only [sub_mul, expectation_sub, expectation_const_mul] at hz
  exact sub_eq_zero.mp hz

/-- The observed sign sum. -/
def partialTotal (A : Finset (Fin N)) (z : Fin N → Bool) :=
  ∑ i ∈ A, (boolSign (z i) : ℝ)

theorem partial_mean (x : ℝ) (A : Finset (Fin N)) (f : (Fin N → Bool) → ℝ)
    (invariant : ∀ i ∉ A, ∀ z, f (toggle i z) = f z) :
    response (fun z => partialTotal A z * f z) x =
      response (fun z => total z * f z) x - (N - A.card : ℝ) * x * response f x := by
  let h (i : Fin N) (z : Fin N → Bool) := (boolSign (z i) : ℝ) * f z
  have unseen : (∑ i ∈ Aᶜ, expectation (mass x) (h i)) = (N - A.card : ℝ) * x * response f x := by
    calc
      _ = ∑ _ ∈ Aᶜ, x * response f x := sum_congr rfl fun i hi =>
        unseen_mean x i f (invariant i (mem_compl.mp hi))
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _), Fintype.card_fin]
        ring
  have whole := expectation_sum univ (mass x) h
  have part := expectation_sum A (mass x) h
  rw [← sum_add_sum_compl A (fun i => expectation (mass x) (h i)), unseen] at whole
  unfold response partialTotal total
  simp only [sum_mul]
  exact part.trans (eq_sub_of_add_eq whole.symm)

end RepeatLower

end WeightedMeans.Statistics.Estimation
