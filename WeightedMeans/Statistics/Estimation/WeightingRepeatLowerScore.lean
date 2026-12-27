module

public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Foundations.Probability.Bernoulli
public import WeightedMeans.Foundations.Probability.Product
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

@[expose] public section

/-! # The score equation for repeated observations of one signed mean

For a sign with mean `x`, multiplying the score equation by `1 - x²` gives a polynomial
identity even at the endpoints. Applying the identity to a constant and to the sign sum
also gives both moments needed for the classical minimax calculation.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Joint probability of an independent sign record. Away from the parameter space this
definition is just its polynomial continuation. -/
def mass (x : ℝ) (z : S → Bool) : ℝ :=
  tensor (fun _ : S => bernoulliVec ((1 + x) / 2)) z

/-- The sum of all signs in one record. -/
def total (z : S → Bool) : ℝ := ∑ i, (boolSign (z i) : ℝ)

/-- The response curve of an arbitrary statistic of the sign record. -/
def response (f : (S → Bool) → ℝ) (x : ℝ) : ℝ :=
  expectation (mass x) f

theorem mass_normalized (x : ℝ) : ∑ z : S → Bool, mass x z = 1 := by
  unfold mass
  rw [tensor_sum]
  have h : ∑ b, bernoulliVec ((1 + x) / 2) b = 1 := by
    rw [Fintype.sum_bool, bernoulliVec_apply_true, bernoulliVec_apply_false]
    ring
  simp only [h, prod_const_one]

theorem mass_isProbVec {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbVec (mass (S := S) x) :=
  isProbVec_tensor fun _ => isProbVec_bernoulliVec (by linarith [hx.1]) (by linarith [hx.2])

private theorem hasDerivAt_atom (b : Bool) (x : ℝ) :
    HasDerivAt (fun t : ℝ => bernoulliVec ((1 + t) / 2) b) ((boolSign b : ℝ) / 2) x := by
  have h : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) x :=
    ((hasDerivAt_id' x).const_add 1).div_const 2
  cases b
  · simpa [bernoulliVec, neg_div] using h.const_sub 1
  · exact h

private theorem atom_score (b : Bool) (x : ℝ) :
    (1 - x ^ 2) * ((boolSign b : ℝ) / 2) =
      bernoulliVec ((1 + x) / 2) b * ((boolSign b : ℝ) - x) := by
  cases b <;> simp [bernoulliVec] <;> ring

private theorem mass_score (z : S → Bool) (x : ℝ) :
    ∃ d, HasDerivAt (fun t => mass t z) d x ∧
      (1 - x ^ 2) * d = mass x z * (total z - Fintype.card S * x) := by
  let q (i : S) (t : ℝ) := bernoulliVec ((1 + t) / 2) (z i)
  let a (i : S) := (boolSign (z i) : ℝ) / 2
  have atom (i : S) (_ : i ∈ univ) : HasDerivAt (q i) (a i) x :=
    hasDerivAt_atom (z i) x
  refine ⟨_, HasDerivAt.fun_finsetProd atom, ?_⟩
  have eq : total z - Fintype.card S * x = ∑ i, ((boolSign (z i) : ℝ) - x) := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rfl
  rw [eq, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : mass x z = (∏ j ∈ univ.erase i, q j x) * q i x :=
    (prod_erase_mul _ _ (mem_univ i)).symm
  rw [h, smul_eq_mul, mul_left_comm, show (1 - x ^ 2) * a i =
      q i x * ((boolSign (z i) : ℝ) - x) from atom_score (z i) x]
  ring

/-- Differentiating the response amounts to multiplying by the centered sign sum. -/
theorem response_derivative (f : (S → Bool) → ℝ) (x : ℝ) :
    ∃ d, HasDerivAt (response f) d x ∧
      (1 - x ^ 2) * d = response (fun z => total z * f z) x -
        Fintype.card S * x * response f x := by
  choose d hd eq using fun z : S → Bool => mass_score z x
  have each (z : S → Bool) (_ : z ∈ univ) :
      HasDerivAt (fun t => mass t z * f z) (d z * f z) x := (hd z).mul_const _
  refine ⟨_, HasDerivAt.fun_sum each, ?_⟩
  unfold response expectation
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, eq]
  ring

theorem total_mean (x : ℝ) : response (total (S := S)) x = Fintype.card S * x := by
  have one : response (fun _ : S → Bool => 1) = fun _ => 1 := by
    funext t
    exact expectation_const_of_sum (mass_normalized t) _
  obtain ⟨d, hd, h⟩ := response_derivative (fun _ : S → Bool => 1) x
  rw [one] at hd h
  have hz : d = 0 := hd.unique (hasDerivAt_const x (1 : ℝ))
  simp only [hz, mul_zero, mul_one] at h
  exact sub_eq_zero.mp h.symm

theorem total_second (x : ℝ) :
    response (fun z : S → Bool => total z * total z) x =
      Fintype.card S * (1 - x ^ 2) + (Fintype.card S * x) ^ 2 := by
  have first : response (total (S := S)) = fun t => (Fintype.card S : ℝ) * t :=
    funext total_mean
  obtain ⟨d, hd, h⟩ := response_derivative (total (S := S)) x
  rw [first] at hd h
  have hz : d = Fintype.card S := by
    simpa using hd.unique ((hasDerivAt_id' x).const_mul (Fintype.card S : ℝ))
  rw [hz] at h
  linarith

end RepeatLower

end WeightedMeans.Statistics.Estimation
