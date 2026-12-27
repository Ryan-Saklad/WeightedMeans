module

public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Uniform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import WeightedMeans.Foundations.Decision.UniformExpectation
import WeightedMeans.Foundations.Probability.SumVariance
import WeightedMeans.Foundations.Probability.UniformLaws
import Mathlib.Tactic

@[expose] public section

/-! # Mean cosine and mean square of a sum with random signs -/

namespace WeightedMeans.Foundations.Probability

open Finset Real
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean of the cosine of a sum with random signs is the product of the cosines. -/
theorem expectation_uniformVec_cos_sign_sum (c : ι → ℝ) :
    expectation (uniformVec (ι → Bool)) (fun u => cos (∑ i, c i * boolSign (u i))) =
      ∏ i, cos (c i) := by
  have product : ∏ i, (2 * Complex.cos (c i)) = ∑ u : ι → Bool,
      Complex.exp (((∑ i, c i * boolSign (u i) : ℝ) : ℂ) * Complex.I) := by
    have two (i : ι) : 2 * Complex.cos (c i) =
        ∑ b : Bool, Complex.exp (((c i * boolSign b : ℝ) : ℂ) * Complex.I) := by
      rw [Fintype.sum_bool, Complex.two_cos]
      simp
    simp only [two]
    rw [Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun u => ?_
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  have left : ∏ i, (2 * Complex.cos (c i)) =
      ((2 ^ Fintype.card ι * ∏ i, cos (c i) : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    push_cast
    rfl
  have real := congrArg Complex.re product
  rw [left, Complex.ofReal_re, Complex.re_sum] at real
  simp only [Complex.exp_ofReal_mul_I_re] at real
  rw [expectation_uniformVec, ← real, Fintype.card_fun, Fintype.card_bool]
  push_cast
  field_simp

/-- The mean square of a sum with random signs is the sum of the squares. -/
theorem expectation_uniformVec_sign_sum_sq (c : ι → ℝ) :
    expectation (uniformVec (ι → Bool)) (fun u => (∑ i, c i * boolSign (u i)) ^ 2) =
      ∑ i, c i ^ 2 := by
  have cross (i j : ι) : expectation (uniformVec (ι → Bool))
      (fun u => (boolSign (u i) : ℝ) * boolSign (u j)) = if i = j then 1 else 0 := by
    split_ifs with h
    · subst h
      simp only [boolSign_mul_self]
      exact expectation_const_of_sum isProbVec_uniformVec.sum_eq_one 1
    · rw [← tensor_uniformVec]
      refine expectation_mul_eq_zero (i := j) (S := {i}) isProbVec_uniformVec.sum_eq_one
        (fun x y same => by rw [same i rfl]) (fun h' => h (Set.mem_singleton_iff.1 h').symm)
        fun x => ?_
      simp only [meanOver, Function.update_self]
      rw [expectation_uniformVec]
      simp
  calc _ = ∑ i, ∑ j, c i * c j * expectation (uniformVec (ι → Bool))
        (fun u => (boolSign (u i) : ℝ) * boolSign (u j)) := by
        simp only [sq, Finset.sum_mul_sum]
        rw [expectation_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [expectation_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← expectation_const_mul]
        exact congrArg _ (funext fun u => by ring)
    _ = ∑ i, c i ^ 2 := by simp [cross, sq]

end WeightedMeans.Foundations.Probability
