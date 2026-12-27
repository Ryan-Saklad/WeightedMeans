module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Product
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Function.DependsOn

@[expose] public section

/-! # The variance of a sum of functions of a few variables each

Finitely many independent variables have finitely many values each. Variable `i` has the law `π i`,
so all variables together have the law `tensor π`. Take some functions `f k`, each of which looks
only at the variables in a set `F k`. If no variable is seen by many of these functions, the sum of
the functions cannot vary much more than the functions do. `variance_sum_le` makes this precise:
give every function a weight `ω k > 0`, and for every variable let the weights of the functions that
see it add up to at most `Ω`. Then

  `Var (∑ k, f k) ≤ Ω * ∑ k, Var (f k) / ω k`.

With all weights equal to one, `Ω` is the largest number of functions that see a common variable.
There is equality if every function `f k` is `ω k` times one and the same function of one variable.

The proof averages over the variables one after the other. `meanOver π i f` is the mean of `f` over
the value of the variable `i`, while all other variables keep their values. The rest
`f - meanOver π i f` has mean zero for all values of the other variables, so the variance of `f` is
the variance of `meanOver π i f` plus the mean square of the rest (`variance_eq_add_meanOver`). Only
the functions that see `i` have a rest, and for these the inequality of Cauchy and Schwarz gives the
factor `Ω`.
-/

namespace WeightedMeans.Foundations.Probability

open Finset Function
open WeightedMeans.Foundations.Decision

variable {I : Type*} [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)] {π : ∀ i, V i → ℝ}
  {f g : (∀ i, V i) → ℝ} {S : Set I} {i : I}

/-! ### The mean over the value of one variable -/

/-- The mean of `f` over the value of the variable `i`, which is drawn with the law `π i`. All other
variables keep their values from `x`. -/
def meanOver (π : ∀ i, V i → ℝ) (i : I) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  expectation (π i) fun c => f (update x i c)

/-- The mean over the value of `i` does not depend on the value of `i`. -/
@[simp]
theorem meanOver_update (π : ∀ i, V i → ℝ) (i : I) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i)
    (c : V i) : meanOver π i f (update x i c) = meanOver π i f x := by
  simp only [meanOver, update_idem]

/-- If `f` depends only on the variables in `S`, its mean over the value of `i` depends only on the
other variables in `S`. -/
theorem dependsOn_meanOver (h : DependsOn f S) (π : ∀ i, V i → ℝ) (i : I) :
    DependsOn (meanOver π i f) (S \ {i}) := by
  intro x y same
  refine congrArg (expectation (π i)) (funext fun c => h fun j hj => ?_)
  rcases eq_or_ne j i with rfl | ne
  · simp
  · simpa [ne] using same j ⟨hj, ne⟩

/-- A function that does not depend on `i` is its own mean over the value of `i`. -/
theorem meanOver_eq_self (one : ∑ c, π i c = 1) (h : DependsOn f S) (hi : i ∉ S) :
    meanOver π i f = f := by
  funext x
  have same (c : V i) : f (update x i c) = f x :=
    h fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  simp only [meanOver, same, expectation_const_of_sum one]

/-- The mean of a sum is the sum of the means. -/
theorem meanOver_sum {κ : Type*} (R : Finset κ) (f : κ → (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    meanOver π i (fun x => ∑ k ∈ R, f k x) x = ∑ k ∈ R, meanOver π i (f k) x :=
  expectation_sum R _ _

/-- What is left of `f` after subtracting its mean over the value of `i` has mean zero over the
value of `i`. -/
theorem meanOver_sub_self (one : ∑ c, π i c = 1) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    meanOver π i (fun x => f x - meanOver π i f x) x = 0 := by
  rw [meanOver, expectation_sub]
  simp only [meanOver_update, expectation_const_of_sum one]
  exact sub_self _

/-! ### Means over all variables -/

section Tensor

variable [Fintype I]

omit [∀ i, Fintype (V i)] in
/-- The weight of an assignment in which the variable `i` has got the value `c`. -/
theorem tensor_update (π : ∀ i, V i → ℝ) (x : ∀ i, V i) (i : I) (c : V i) :
    tensor π (update x i c) = π i c * ∏ j ∈ univ \ {i}, π j (x j) := by
  simp only [tensor, apply_update (fun j => π j) x i c]
  exact prod_update_of_mem (mem_univ i) _ _

/-- To take the mean of `f`, one can first take the mean over the value of one variable. -/
theorem expectation_meanOver (one : ∑ c, π i c = 1) (f : (∀ i, V i) → ℝ) :
    expectation (tensor π) (meanOver π i f) = expectation (tensor π) f := by
  -- exchange the value of `i` in `x` with a new value
  let swap (z : V i × ∀ j, V j) : V i × ∀ j, V j := (z.2 i, update z.2 i z.1)
  have twice : Involutive swap := fun z => by simp [swap]
  let F (z : V i × ∀ j, V j) : ℝ := π i z.1 * (tensor π z.2 * f z.2)
  have new (c : V i) (x : ∀ j, V j) :
      F (swap (c, x)) = tensor π x * (π i c * f (update x i c)) := by
    have old := tensor_update π x i (x i)
    rw [update_eq_self] at old
    simp only [F, swap, tensor_update, old]
    ring
  calc expectation (tensor π) (meanOver π i f) = ∑ c, ∑ x, F (swap (c, x)) := by
        rw [sum_comm]
        simp only [new, ← mul_sum]
        rfl
    _ = ∑ z, F z := by
        rw [← Fintype.sum_prod_type (fun z => F (swap z))]
        exact Equiv.sum_comp twice.toPerm F
    _ = expectation (tensor π) f := by
        rw [Fintype.sum_prod_type]
        simp only [F, ← mul_sum, ← sum_mul, one, one_mul]
        rfl

/-- If `g` does not depend on the variable `i`, and `f` has mean zero over the value of `i`, their
product has mean zero. -/
theorem expectation_mul_eq_zero (one : ∑ c, π i c = 1) (hg : DependsOn g S) (hi : i ∉ S)
    (hf : ∀ x, meanOver π i f x = 0) : expectation (tensor π) (fun x => g x * f x) = 0 := by
  have same (x : ∀ i, V i) (c : V i) : g (update x i c) = g x :=
    hg fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have zero (x : ∀ i, V i) : meanOver π i (fun x => g x * f x) x = 0 := by
    have := hf x
    simp only [meanOver] at this
    simp only [meanOver, same, expectation_const_mul, this, mul_zero]
  rw [← expectation_meanOver one]
  simp [expectation, zero]

/-- **One variable at a time.** The variance of `f` is the variance of its mean over the value of
`i`, plus the mean square of the rest. -/
theorem variance_eq_add_meanOver (one : IsRowNormalized π) (i : I) (f : (∀ i, V i) → ℝ) :
    variance (tensor π) f = variance (tensor π) (meanOver π i f) +
      expectation (tensor π) fun x => (f x - meanOver π i f x) ^ 2 := by
  have total : ∑ x, tensor π x = 1 := tensor_normalized π one
  have cross : expectation (tensor π)
      (fun x => meanOver π i f x * (f x - meanOver π i f x)) = 0 :=
    expectation_mul_eq_zero (one i) (dependsOn_meanOver (dependsOn_univ f) π i) (by simp)
      (meanOver_sub_self (one i) f)
  have square (x : ∀ i, V i) : f x ^ 2 = meanOver π i f x ^ 2 +
      2 * (meanOver π i f x * (f x - meanOver π i f x)) + (f x - meanOver π i f x) ^ 2 := by
    ring
  rw [variance_eq_sub total, variance_eq_sub total, expectation_meanOver (one i)]
  simp only [square, expectation_add, expectation_const_mul, cross]
  ring

/-! ### The variance of a sum -/

/-- **The variance of a sum.** Finitely many independent variables have finitely many values each,
with the laws `π i`. The function `f k` depends only on the variables in `F k`, and it has a weight
`ω k > 0`. For every variable, let the weights of the functions that see it add up to at most `Ω`.
Then the variance of the sum of the functions is at most `Ω` times the sum of the quotients
`variance (f k) / ω k`. -/
theorem variance_sum_le (hπ : ∀ i, IsProbVec (π i)) {κ : Type*} {R : Finset κ}
    {f : κ → (∀ i, V i) → ℝ} {F : κ → Finset I} (dep : ∀ k ∈ R, DependsOn (f k) (F k))
    {ω : κ → ℝ} (ω_pos : ∀ k ∈ R, 0 < ω k) {Ω : ℝ} (cover : ∀ i, ∑ k ∈ R with i ∈ F k, ω k ≤ Ω) :
    variance (tensor π) (fun x => ∑ k ∈ R, f k x) ≤
      Ω * ∑ k ∈ R, variance (tensor π) (f k) / ω k := by
  have one (i : I) : ∑ c, π i c = 1 := (hπ i).sum_eq_one
  have law := isProbVec_tensor hπ
  -- one variable after the other: at the end all functions are constant
  suffices ∀ (S : Finset I) (f : κ → (∀ i, V i) → ℝ), (∀ k ∈ R, DependsOn (f k) (F k)) →
      (∀ k ∈ R, DependsOn (f k) S) → variance (tensor π) (fun x => ∑ k ∈ R, f k x) ≤
        Ω * ∑ k ∈ R, variance (tensor π) (f k) / ω k from
    this univ f dep fun k _ => by simpa using dependsOn_univ (f k)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f _ const
    have still {h : (∀ i, V i) → ℝ} (hh : ∀ x y, h x = h y) : variance (tensor π) h = 0 := by
      have (x : ∀ i, V i) : centered (tensor π) h x = 0 := by
        have : h = fun _ => h x := funext fun y => hh y x
        rw [centered, this, expectation_const_of_sum law.sum_eq_one, sub_self]
      simp [variance, expectation, this]
    have eq (k : κ) (hk : k ∈ R) (x y : ∀ i, V i) : f k x = f k y :=
      const k hk fun i hi => by simp at hi
    rw [still fun x y => sum_congr rfl fun k hk => eq k hk x y,
      sum_eq_zero fun k hk => by rw [still (eq k hk), zero_div], mul_zero]
  | insert i S hi ih =>
    intro f dep supp
    let g (k : κ) := meanOver π i (f k)
    have mean := ih g (fun k hk => (dependsOn_meanOver (dep k hk) π i).mono Set.sdiff_subset)
      fun k hk => (dependsOn_meanOver (supp k hk) π i).mono fun j hj => by
        simpa using (mem_insert.1 (mem_coe.1 hj.1)).resolve_left hj.2
    -- only the functions that see `i` have a rest
    have rest (x : ∀ i, V i) : (∑ k ∈ R, f k x - meanOver π i (fun x => ∑ k ∈ R, f k x) x) ^ 2 ≤
        Ω * ∑ k ∈ R, (f k x - g k x) ^ 2 / ω k := by
      have seen : ∑ k ∈ R, f k x - meanOver π i (fun x => ∑ k ∈ R, f k x) x =
          ∑ k ∈ R with i ∈ F k, (f k x - g k x) := by
        rw [meanOver_sum, ← sum_sub_distrib]
        refine (sum_filter_of_ne fun k hk ne => ?_).symm
        by_contra no
        exact ne (sub_eq_zero.2 (congrFun (meanOver_eq_self (one i) (dep k hk) (by simpa)) x).symm)
      have part {k : κ} (hk : k ∈ R) : 0 ≤ (f k x - g k x) ^ 2 / ω k :=
        div_nonneg (sq_nonneg _) (ω_pos k hk).le
      rw [seen]
      calc (∑ k ∈ R with i ∈ F k, (f k x - g k x)) ^ 2
          ≤ (∑ k ∈ R with i ∈ F k, ω k) * ∑ k ∈ R with i ∈ F k, (f k x - g k x) ^ 2 / ω k :=
            sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k hk => (ω_pos k (mem_filter.1 hk).1).le)
              (fun k hk => part (mem_filter.1 hk).1) fun k hk =>
                (mul_div_cancel₀ _ (ω_pos k (mem_filter.1 hk).1).ne').ge
        _ ≤ Ω * ∑ k ∈ R with i ∈ F k, (f k x - g k x) ^ 2 / ω k :=
            mul_le_mul_of_nonneg_right (cover i) (sum_nonneg fun k hk => part (mem_filter.1 hk).1)
        _ ≤ Ω * ∑ k ∈ R, (f k x - g k x) ^ 2 / ω k :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k hk _ => part hk)
              ((sum_nonneg fun k hk => (ω_pos k (mem_filter.1 hk).1).le).trans (cover i))
    calc variance (tensor π) (fun x => ∑ k ∈ R, f k x)
        = variance (tensor π) (fun x => ∑ k ∈ R, g k x) + expectation (tensor π) fun x =>
            (∑ k ∈ R, f k x - meanOver π i (fun x => ∑ k ∈ R, f k x) x) ^ 2 := by
          rw [variance_eq_add_meanOver one i, funext (meanOver_sum R f)]
      _ ≤ Ω * ∑ k ∈ R, variance (tensor π) (g k) / ω k +
            expectation (tensor π) fun x => Ω * ∑ k ∈ R, (f k x - g k x) ^ 2 / ω k :=
          add_le_add mean (expectation_mono law.nonneg rest)
      _ = Ω * ∑ k ∈ R, variance (tensor π) (f k) / ω k := by
          rw [expectation_const_mul, expectation_sum, ← mul_add, ← sum_add_distrib]
          refine congrArg _ (sum_congr rfl fun k _ => ?_)
          rw [variance_eq_add_meanOver one i (f k), add_div]
          simp only [div_eq_mul_inv, expectation_mul_const]
          rfl

end Tensor

end WeightedMeans.Foundations.Probability
