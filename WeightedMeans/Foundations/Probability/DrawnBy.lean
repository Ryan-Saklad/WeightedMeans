module

public import WeightedMeans.Foundations.Probability.SumVariance

@[expose] public section

/-! # Variables that are drawn one after the other

Finitely many variables have finitely many values each, and `rank` lists them one after the other.
Let `P` be the law of all variables. *Under `P` the variable `k` is drawn by a rule* (`DrawnBy`) if
the following holds: once the variables before `k` have their values, `k` has the law that the rule
gives for these values. In other words, the rule is the conditional law of `k` given all variables
before it. The definition speaks about means: to compute the mean of a function of the variables up
to `k`, one can draw the value of `k` anew by the rule. So no conditional probability has to be
divided by anything.

* A mixture of laws keeps every rule that all of them have (`DrawnBy.sum`).
* Let `f k` be functions of the variables up to `k` whose means under the rule of `k` are zero. Then
  the mean square of their sum is the sum of their mean squares (`expectation_sq_sum_of_drawnBy`).
* If all variables are independent, each one is drawn by its own law (`drawnBy_tensor`). So the
  mean square of a sum of independent numbers with mean zero is the sum of their mean squares
  (`expectation_sq_sum_tensor`).
-/

namespace WeightedMeans.Foundations.Probability

open Finset Function
open WeightedMeans.Foundations.Decision

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]
  {P : (∀ i, A i) → ℝ} {rank : ι → ℕ} {k : ι} {rule : (∀ i, A i) → A k → ℝ}

/-- Under the law `P` the variable `k` is drawn by `rule` once the variables before it have their
values. To compute the mean of a function of the variables up to `k`, one can replace the value of
`k` by a new one with the law `rule v`, where `v` are the values of the variables. -/
def DrawnBy (P : (∀ i, A i) → ℝ) (rank : ι → ℕ) (k : ι) (rule : (∀ i, A i) → A k → ℝ) : Prop :=
  ∀ f : (∀ i, A i) → ℝ, DependsOn f {j | rank j ≤ rank k} →
    expectation P f = expectation P fun v => expectation (rule v) fun a => f (update v k a)

namespace DrawnBy

/-- If `k` is drawn by the same rule under several laws, then also under every weighted sum of
them. -/
theorem sum {L : Type*} [Fintype L] {Q : L → (∀ i, A i) → ℝ}
    (h : ∀ l, DrawnBy (Q l) rank k rule) (w : L → ℝ) :
    DrawnBy (fun v => ∑ l, w l * Q l v) rank k rule := by
  intro f hf
  have split (g : (∀ i, A i) → ℝ) :
      expectation (fun v => ∑ l, w l * Q l v) g = ∑ l, w l * expectation (Q l) g := by
    simp only [expectation, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [split, split]
  exact sum_congr rfl fun l _ => by rw [h l f hf]

/-- Let `g` be a function of the variables before `k`, and let `f` be a function of the variables up
to `k` whose mean under the rule of `k` is always zero. Then their product has mean zero. -/
theorem expectation_mul_eq_zero (h : DrawnBy P rank k rule) {f g : (∀ i, A i) → ℝ}
    (hg : DependsOn g {j | rank j < rank k}) (hf : DependsOn f {j | rank j ≤ rank k})
    (zero : ∀ v, expectation (rule v) (fun a => f (update v k a)) = 0) :
    expectation P (fun v => g v * f v) = 0 := by
  have still (v : ∀ i, A i) (a : A k) : g (update v k a) = g v :=
    hg fun j hj => update_of_ne (by rintro rfl; simp at hj) _ _
  have earlier : {j | rank j < rank k} ⊆ {j | rank j ≤ rank k} :=
    fun j hj => by simpa using le_of_lt (by simpa using hj)
  rw [h _ fun v v' same => by rw [hg.mono earlier same, hf same]]
  simp only [still, expectation_const_mul, zero, mul_zero]
  simp [expectation]

end DrawnBy

/-- **Mean squares add up.** Let every variable `k` in `K` be drawn by the rule `rule k`. For each
of them let `f k` be a function of the variables up to `k` whose mean under the rule of `k` is
always zero. Then the mean square of the sum of these functions is the sum of their mean squares. -/
theorem expectation_sq_sum_of_drawnBy (inj : Injective rank) {K : Finset ι}
    {rule : ∀ k, (∀ i, A i) → A k → ℝ} (law : ∀ k ∈ K, DrawnBy P rank k (rule k))
    {f : ι → (∀ i, A i) → ℝ} (dep : ∀ k ∈ K, DependsOn (f k) {j | rank j ≤ rank k})
    (zero : ∀ k ∈ K, ∀ v, expectation (rule k v) (fun a => f k (update v k a)) = 0) :
    expectation P (fun v => (∑ k ∈ K, f k v) ^ 2) = ∑ k ∈ K, expectation P fun v => f k v ^ 2 := by
  have cross {j k : ι} (hj : j ∈ K) (hk : k ∈ K) (lt : rank j < rank k) :
      expectation P (fun v => f j v * f k v) = 0 :=
    (law k hk).expectation_mul_eq_zero ((dep j hj).mono fun i hi => by
      simpa using lt_of_le_of_lt (by simpa using hi) lt)
      (dep k hk) (zero k hk)
  simp only [sq, sum_mul_sum, expectation_sum]
  refine sum_congr rfl fun j hj => sum_eq_single_of_mem j hj fun k hk ne => ?_
  rcases lt_or_gt_of_ne (inj.ne ne) with lt | lt
  · simpa only [mul_comm] using cross hk hj lt
  · exact cross hj hk lt

/-- If the variables are independent, each of them is drawn by its own law, in every order. -/
theorem drawnBy_tensor {π : ∀ i, A i → ℝ} (one : ∑ a, π k a = 1) (rank : ι → ℕ) :
    DrawnBy (tensor π) rank k fun _ => π k :=
  fun f _ => (expectation_meanOver one f).symm

/-- A function of one of several independent variables has the mean that it has under the law of
this variable. -/
theorem expectation_eval_tensor {π : ∀ i, A i → ℝ} (one : IsRowNormalized π) (i : ι)
    (g : A i → ℝ) : expectation (tensor π) (fun v => g (v i)) = expectation (π i) g := by
  rw [← expectation_meanOver (one i)]
  have : meanOver π i (fun v => g (v i)) = fun _ => expectation (π i) g := by
    funext v
    simp only [meanOver, update_self]
  rw [this, expectation_const_of_sum (tensor_normalized _ one)]

/-- **Independent numbers.** The mean square of a sum of independent numbers with mean zero is the
sum of their mean squares. -/
theorem expectation_sq_sum_tensor {π : ∀ i, A i → ℝ} (one : IsRowNormalized π)
    {g : ∀ i, A i → ℝ} (zero : ∀ i, expectation (π i) (g i) = 0) :
    expectation (tensor π) (fun v => (∑ i, g i (v i)) ^ 2) =
      ∑ i, expectation (π i) fun a => g i a ^ 2 := by
  let order (i : ι) : ℕ := Fintype.equivFin ι i
  have inj : Injective order := Fin.val_injective.comp (Fintype.equivFin ι).injective
  rw [expectation_sq_sum_of_drawnBy inj (rule := fun i _ => π i)
    (fun i _ => drawnBy_tensor (one i) order) (f := fun i v => g i (v i))
    (fun i _ v v' same => congrArg (g i) (same i (by simp))) fun i _ v => by
      simpa only [update_self] using zero i]
  exact sum_congr rfl fun i _ => expectation_eval_tensor one i fun a => g i a ^ 2

end WeightedMeans.Foundations.Probability
