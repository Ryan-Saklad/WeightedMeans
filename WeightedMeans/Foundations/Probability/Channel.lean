module

public import WeightedMeans.Foundations.Probability.Coupling

@[expose] public section

/-! # Output law and joint table of a finite kernel

For an input law `p : X → ℝ` and a table `K : X → Y → ℝ`:

* `mixRows p K y = ∑ x, p x * K x y` is the output law, the average of the
  rows of `K` against `p`;
* `jointMass p K x y = p x * K x y` is the joint table of the input and the
  output.

For a row-stochastic `K` and nonnegative `p`, the joint table is a coupling of
`p` and `mixRows p K` (`isCoupling_jointMass`), and the output law is the
second marginal of the joint table (`mixRows_eq_pushMass_jointMass`). A
deterministic map is the kernel with indicator rows (`mixRows_indicator`),
and composing kernels composes output laws (`mixRows_mixRows`). Total
variation contracts under a common kernel (`totalVariation_mixRows_le`) and is
bounded by the averaged row distance under a common input (`tv_mixture_le`). -/

namespace WeightedMeans.Foundations.Probability

open Finset

noncomputable section

variable {X Y Z : Type*}

/-- The output law of the table `K` on the input law `p`: the rows of `K`
averaged against `p`. -/
def mixRows [Fintype X] (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x * K x y

/-- The joint table of an input law `p` and the table `K`: mass `p x * K x y`
at the input `x` and output `y`. -/
def jointMass (p : X → ℝ) (K : X → Y → ℝ) (x : X) (y : Y) : ℝ := p x * K x y

section Basic

variable [Fintype X]

theorem mixRows_nonneg {p : X → ℝ} {K : X → Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hK : ∀ x y, 0 ≤ K x y) (y : Y) : 0 ≤ mixRows p K y :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (hK x y)

/-- A row-stochastic table maps probability vectors to probability vectors. -/
theorem isProbVec_mixRows [Fintype Y] {p : X → ℝ} {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (hp : IsProbVec p) : IsProbVec (mixRows p K) :=
  hK.mix hp

/-- A row-stochastic table preserves total mass. -/
theorem sum_mixRows [Fintype Y] (p : X → ℝ) {K : X → Y → ℝ} (hK : IsRowStochastic K) :
    ∑ y, mixRows p K y = ∑ x, p x := by
  unfold mixRows
  rw [sum_comm]
  simp only [← mul_sum, hK.sum_eq_one, mul_one]

/-- The joint table of a row-stochastic table couples the input law with the
output law. -/
theorem isCoupling_jointMass [Fintype Y] {p : X → ℝ} {K : X → Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hK : IsRowStochastic K) : IsCoupling p (mixRows p K) (jointMass p K) where
  nonneg x y := mul_nonneg (hp x) (hK.nonneg x y)
  row x := by simp only [jointMass, ← mul_sum, hK.sum_eq_one, mul_one]
  col _ := rfl

theorem isProbVec_jointMass [Fintype Y] {p : X → ℝ} {K : X → Y → ℝ} (hp : IsProbVec p)
    (hK : IsRowStochastic K) : IsProbVec (Function.uncurry (jointMass p K)) := by
  refine ⟨fun z => mul_nonneg (hp.nonneg z.1) (hK.nonneg z.1 z.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [Function.uncurry_apply_pair, jointMass, ← mul_sum, hK.sum_eq_one, mul_one,
    hp.sum_eq_one]

/-- The output law is the second marginal of the joint table. -/
theorem mixRows_eq_pushMass_jointMass [Fintype Y] [DecidableEq Y] (p : X → ℝ)
    (K : X → Y → ℝ) : mixRows p K = pushMass Prod.snd (Function.uncurry (jointMass p K)) := by
  funext y
  simp [mixRows, pushMass, jointMass, Fintype.sum_prod_type]

/-- For a row-stochastic table, the input law is the first marginal of the
joint table. -/
theorem pushMass_fst_jointMass [Fintype Y] [DecidableEq X] (p : X → ℝ) {K : X → Y → ℝ}
    (hK : IsRowStochastic K) : pushMass Prod.fst (Function.uncurry (jointMass p K)) = p := by
  funext x
  rw [pushMass, Fintype.sum_prod_type]
  have row (x' : X) : (∑ y, if (x', y).1 = x then Function.uncurry (jointMass p K) (x', y) else 0) =
      if x' = x then p x' else 0 := by
    by_cases h : x' = x
    · subst h
      simp [jointMass, ← mul_sum, hK.sum_eq_one]
    · simp [h]
  simp only [row, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A deterministic map is the table with indicator rows: its output law is
the pushforward. -/
theorem mixRows_indicator [DecidableEq Y] (p : X → ℝ) (f : X → Y) :
    mixRows p (fun x y => if f x = y then 1 else 0) = pushMass f p := by
  funext y
  simp [mixRows, pushMass]

/-- Applying `K` and then `L` gives the output law of the composite table,
whose row `x` is `mixRows (K x) L`. -/
theorem mixRows_mixRows [Fintype Y] (p : X → ℝ) (K : X → Y → ℝ) (L : Y → Z → ℝ) :
    mixRows (mixRows p K) L = mixRows p (fun x => mixRows (K x) L) := by
  funext z
  simp only [mixRows, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

omit [Fintype X] in
/-- The composite of two row-stochastic tables is row-stochastic. -/
theorem isRowStochastic_mixRows [Fintype Y] [Fintype Z] {K : X → Y → ℝ} {L : Y → Z → ℝ}
    (hK : IsRowStochastic K) (hL : IsRowStochastic L) :
    IsRowStochastic (fun x => mixRows (K x) L) :=
  fun x => hL.mix (hK x)

/-- A table with constant rows `q` outputs `q` scaled by the input mass. -/
theorem mixRows_const (p : X → ℝ) (q : Y → ℝ) :
    mixRows p (fun _ => q) = fun y => (∑ x, p x) * q y := by
  funext y
  simp [mixRows, sum_mul]

end Basic

section TotalVariation

variable [Fintype X] [Fintype Y]

/-- Total variation contracts under a common row-stochastic table. -/
theorem totalVariation_mixRows_le {K : X → Y → ℝ} (hK : IsRowStochastic K) (p q : X → ℝ) :
    totalVariation (mixRows p K) (mixRows q K) ≤ totalVariation p q := by
  unfold totalVariation mixRows
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ y, |∑ x, p x * K x y - ∑ x, q x * K x y| = ∑ y, |∑ x, (p x - q x) * K x y| := by
      simp only [sub_mul, sum_sub_distrib]
    _ ≤ ∑ y, ∑ x, |p x - q x| * K x y := by
      apply sum_le_sum
      intro y _
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hK.nonneg x y)]
    _ = ∑ x, |p x - q x| := by
      rw [sum_comm]
      simp only [← mul_sum, hK.sum_eq_one, mul_one]

/-- Total variation of two common weighted sums is bounded by the
weighted sum of the component total variations. -/
theorem tv_mixture_le (w : X → ℝ) (nonneg : ∀ x, 0 ≤ w x) (p q : X → Y → ℝ) :
    totalVariation (fun y => ∑ x, w x * p x y) (fun y => ∑ x, w x * q x y) ≤
      ∑ x, w x * totalVariation (p x) (q x) := by
  calc
    _ = (∑ y, |∑ x, w x * (p x y - q x y)|) / 2 := by
      simp only [totalVariation, mul_sub, Finset.sum_sub_distrib]
    _ ≤ (∑ y, ∑ x, w x * |p x y - q x y|) / 2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Finset.sum_le_sum
      intro y _
      simpa [abs_mul, abs_of_nonneg (nonneg _)] using
        Finset.abs_sum_le_sum_abs (fun x => w x * (p x y - q x y)) Finset.univ
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_div]
      simp only [totalVariation, ← Finset.mul_sum, mul_div_assoc]

/-- `tv_mixture_le` for output laws: two tables applied to a common input law
are at total variation at most the input-averaged row total variation. -/
theorem totalVariation_mixRows_le_average {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (K L : X → Y → ℝ) :
    totalVariation (mixRows p K) (mixRows p L) ≤ ∑ x, p x * totalVariation (K x) (L x) :=
  tv_mixture_le p hp K L

end TotalVariation

section JointEvents

variable [Fintype X] [Fintype Y]

/-- An event of the joint table has mass the input-averaged mass of its fibres. -/
theorem eventMass_joint_fiber (p : X → ℝ) (K : X → Y → ℝ) (E : Set (X × Y)) :
    eventMass (Function.uncurry (jointMass p K)) E =
      ∑ x, p x * eventMass (K x) {y | (x, y) ∈ E} := by
  classical
  simp only [eventMass_def, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    jointMass, Finset.mul_sum, mul_ite, mul_zero, Set.mem_setOf_eq]

end JointEvents

end

end WeightedMeans.Foundations.Probability
