module

public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Statistics.Estimation.WeightingStatement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Six numbers in three pairs: a method that beats every weighting

Six unknown numbers between `-1` and `1` form three pairs. A fair coin for each pair shows one of
its two numbers. Wanted is the mean of the six numbers.

* `weighting_error_le` and `le_weighting_error`: the best weighting has worst error `(2 - √3) / 2`,
  which is about `0.1340`.
* `method_error_le` and `le_method_error`: the best method has worst error `(21 - 4 * √17) / 36`,
  which is about `0.1252`. It answers `(9 - √17) / 24` times the sum of the seen numbers plus
  `(5 - √17) / 24` times their product.
* `exists_method_beating_every_weighting`: the first number is more than `1.069` times the second.
  So the factor in `WeightingWithinHalfPi` cannot be `1`.
-/

namespace WeightedMeans.Statistics.Estimation.Examples.ThreePairs

open Finset WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Probability Real

noncomputable section

/-- One of the six numbers: the pair and the place in the pair. -/
abbrev Member := Fin 3 × Bool

/-- The results of the three coins. -/
abbrev Coins := Bool × Bool × Bool

/-- The eight results of three fair coins are equally likely. -/
def fairCoins : Coins → ℝ := fun _ => 1 / 8

/-- The coins show one number of each pair. -/
def shown (ω : Coins) : Finset Member := {(0, ω.1), (1, ω.2.1), (2, ω.2.2)}

/-- The error of a method when the six numbers are `x`. Wanted is their mean. -/
def pairsError (Q : Method fun ω => ↥(shown ω)) (x : Member → ℝ) : ℝ :=
  samplingError fairCoins shown (fun _ _ => 1 / 6) Q x

theorem isProbVec_fairCoins : IsProbVec fairCoins :=
  ⟨fun _ => by norm_num [fairCoins], by
    norm_num [fairCoins, Fintype.sum_prod_type, Fintype.sum_bool]⟩

theorem sum_shown (ω : Coins) (f : Member → ℝ) :
    ∑ j ∈ shown ω, f j = f (0, ω.1) + f (1, ω.2.1) + f (2, ω.2.2) := by
  rw [shown, sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]

theorem prod_shown (ω : Coins) (f : Member → ℝ) :
    ∏ j ∈ shown ω, f j = f (0, ω.1) * f (1, ω.2.1) * f (2, ω.2.2) := by
  rw [shown, prod_insert (by simp), prod_insert (by simp), prod_singleton, mul_assoc]

section Upper

/-- The answer is `c₁` times the sum plus `c₃` times the product of the seen numbers. -/
def rule (c₁ c₃ : ℝ) : Method fun ω => ↥(shown ω) := fun _ y => c₁ * ∑ j, y j + c₃ * ∏ j, y j

/-- The squared error of `rule c₁ c₃`, averaged over the three coins. The number `s i` is half the
sum of pair `i`, and `d i` is half its difference. -/
theorem pairsError_rule (c₁ c₃ : ℝ) (x : Member → ℝ) {s d : Fin 3 → ℝ}
    (hs : ∀ i, s i = (x (i, true) + x (i, false)) / 2)
    (hd : ∀ i, d i = (x (i, true) - x (i, false)) / 2) :
    pairsError (rule c₁ c₃) x =
      ((c₁ - 1 / 3) * (s 0 + s 1 + s 2) + c₃ * (s 0 * s 1 * s 2)) ^ 2 +
        d 0 ^ 2 * (c₁ + c₃ * (s 1 * s 2)) ^ 2 + d 1 ^ 2 * (c₁ + c₃ * (s 0 * s 2)) ^ 2 +
        d 2 ^ 2 * (c₁ + c₃ * (s 0 * s 1)) ^ 2 + c₃ ^ 2 * (s 0 ^ 2 * (d 1 ^ 2 * d 2 ^ 2) +
          s 1 ^ 2 * (d 0 ^ 2 * d 2 ^ 2) + s 2 ^ 2 * (d 0 ^ 2 * d 1 ^ 2) +
          d 0 ^ 2 * d 1 ^ 2 * d 2 ^ 2) := by
  have total : ∑ i : Member, 1 / 6 * x i = (x (0, true) + x (0, false) + (x (1, true) +
      x (1, false)) + (x (2, true) + x (2, false))) / 6 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    ring
  simp only [pairsError, samplingError, expectation, rule, total, fairCoins]
  simp_rw [sum_coe_sort (shown _) x, prod_coe_sort (shown _) x, sum_shown, prod_shown]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hs, hd]
  ring

/-- A function that is convex in each coordinate is largest on a cube at a corner. -/
theorem le_of_corners {ι : Type*} [Fintype ι] [DecidableEq ι] {E : (ι → ℝ) → ℝ} {V : ℝ}
    (convex : ∀ x i t, |t| ≤ 1 → E (Function.update x i t) ≤
      (1 + t) / 2 * E (Function.update x i 1) + (1 - t) / 2 * E (Function.update x i (-1)))
    (corner : ∀ x, (∀ i, x i = 1 ∨ x i = -1) → E x ≤ V) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    E x ≤ V := by
  suffices h : ∀ s : Finset ι, ∀ x : ι → ℝ, (∀ i ∈ s, |x i| ≤ 1) →
      (∀ i ∉ s, x i = 1 ∨ x i = -1) → E x ≤ V from
    h univ x (fun i _ => hx i) fun i hi => absurd (mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ h => corner x fun i => h i (notMem_empty i)
  | insert i s hi ih =>
    intro x hs hc
    have hxi := abs_le.1 (hs i (mem_insert_self i s))
    have last (e : ℝ) (he : e = 1 ∨ e = -1) : E (Function.update x i e) ≤ V := by
      refine ih _ (fun j hj => ?_) fun j hj => ?_
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
        exact hs j (mem_insert_of_mem hj)
      · by_cases h : j = i
        · subst h
          simpa using he
        · rw [Function.update_of_ne h]
          exact hc j (by simp [h, hj])
    have split := convex x i (x i) (hs i (mem_insert_self i s))
    rw [Function.update_eq_self] at split
    have up := mul_le_mul_of_nonneg_left (last 1 (.inl rfl)) (by linarith : 0 ≤ (1 + x i) / 2)
    have down := mul_le_mul_of_nonneg_left (last (-1) (.inr rfl)) (by linarith : 0 ≤ (1 - x i) / 2)
    linarith

/-- The error of `rule c₁ c₃` is convex in each of the six numbers. -/
theorem convex_rule (c₁ c₃ : ℝ) (x : Member → ℝ) (i : Member) (t : ℝ) (ht : |t| ≤ 1) :
    pairsError (rule c₁ c₃) (Function.update x i t) ≤
      (1 + t) / 2 * pairsError (rule c₁ c₃) (Function.update x i 1) +
        (1 - t) / 2 * pairsError (rule c₁ c₃) (Function.update x i (-1)) := by
  have affine (ω : Coins) : ∃ α β : ℝ, ∀ t, rule c₁ c₃ ω (fun j => Function.update x i t j) -
      ∑ j, 1 / 6 * Function.update x i t j = α + β * t := by
    simp only [rule, ← mul_sum]
    by_cases hi : i ∈ shown ω
    · refine ⟨c₁ * ∑ j ∈ shown ω \ {i}, x j - 1 / 6 * ∑ j ∈ univ \ {i}, x j,
        c₁ + c₃ * ∏ j ∈ shown ω \ {i}, x j - 1 / 6, fun t => ?_⟩
      rw [sum_coe_sort (shown ω) (Function.update x i t),
        prod_coe_sort (shown ω) (Function.update x i t), sum_update_of_mem hi,
        prod_update_of_mem hi, sum_update_of_mem (mem_univ i)]
      ring
    · refine ⟨c₁ * ∑ j ∈ shown ω, x j + c₃ * ∏ j ∈ shown ω, x j - 1 / 6 * ∑ j ∈ univ \ {i}, x j,
        -(1 / 6), fun t => ?_⟩
      rw [sum_coe_sort (shown ω) (Function.update x i t),
        prod_coe_sort (shown ω) (Function.update x i t), sum_update_of_notMem hi,
        prod_update_of_notMem hi, sum_update_of_mem (mem_univ i)]
      ring
  choose α β line using affine
  simp only [pairsError, samplingError, expectation, line, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have small : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  have := mul_nonneg (sq_nonneg (β ω)) (sub_nonneg.2 small)
  simp only [fairCoins]
  linarith

/-- The worst error of `rule c₁ c₃` over numbers between `-1` and `1` is found on six kinds of
populations. A pair is equal or mixed, and two equal pairs have the same or opposite signs. -/
theorem rule_le {c₁ c₃ V : ℝ} (h₁ : (3 * (c₁ - 1 / 3) + c₃) ^ 2 ≤ V)
    (h₂ : (c₁ - 1 / 3 - c₃) ^ 2 ≤ V) (h₃ : 4 * (c₁ - 1 / 3) ^ 2 + (c₁ + c₃) ^ 2 ≤ V)
    (h₄ : (c₁ - c₃) ^ 2 ≤ V) (h₅ : (c₁ - 1 / 3) ^ 2 + 2 * c₁ ^ 2 + c₃ ^ 2 ≤ V)
    (h₆ : 3 * c₁ ^ 2 + c₃ ^ 2 ≤ V) {x : Member → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    pairsError (rule c₁ c₃) x ≤ V := by
  refine le_of_corners (convex_rule c₁ c₃) (fun x hx => ?_) hx
  let s : Fin 3 → ℝ := fun i => (x (i, true) + x (i, false)) / 2
  let d : Fin 3 → ℝ := fun i => (x (i, true) - x (i, false)) / 2
  rw [pairsError_rule c₁ c₃ x (s := s) (d := d) (fun _ => rfl) fun _ => rfl]
  have pair (i : Fin 3) : (s i = 1 ∨ s i = -1) ∧ d i ^ 2 = 0 ∨ s i = 0 ∧ d i ^ 2 = 1 := by
    rcases hx (i, true) with h | h <;> rcases hx (i, false) with h' | h' <;>
      norm_num [s, d, h, h']
  rcases pair 0 with ⟨a₀ | a₀, e₀⟩ | ⟨a₀, e₀⟩ <;> rcases pair 1 with ⟨a₁ | a₁, e₁⟩ | ⟨a₁, e₁⟩ <;>
    rcases pair 2 with ⟨a₂ | a₂, e₂⟩ | ⟨a₂, e₂⟩ <;> rw [a₀, a₁, a₂, e₀, e₁, e₂] <;> linarith

/-- **A good weighting.** Three equal weights `(3 - √3) / 6` have an error of at most
`(2 - √3) / 2`. -/
theorem weighting_error_le : ∃ w : (ω : Coins) → shown ω → ℝ, ∀ x : Member → ℝ,
    (∀ i, |x i| ≤ 1) → pairsError (weighting w) x ≤ (2 - √3) / 2 := by
  have root : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have low : 1.73 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨fun _ _ => (3 - √3) / 6, fun x hx => ?_⟩
  have same : weighting (fun (ω : Coins) (_ : shown ω) => (3 - √3) / 6) =
      rule ((3 - √3) / 6) 0 := by
    funext ω y
    simp [weighting, rule, mul_sum]
  rw [same]
  refine rule_le ?_ ?_ ?_ ?_ ?_ ?_ hx <;> nlinarith

/-- **A better method.** It answers `(9 - √17) / 24` times the sum plus `(5 - √17) / 24` times the
product of the seen numbers. Its error is at most `(21 - 4 * √17) / 36`. -/
theorem method_error_le : ∃ Q : Method fun ω => ↥(shown ω), ∀ x : Member → ℝ,
    (∀ i, |x i| ≤ 1) → pairsError Q x ≤ (21 - 4 * √17) / 36 := by
  have root : √17 ^ 2 = 17 := sq_sqrt (by norm_num)
  have low : 4.12 < √17 := lt_sqrt_of_sq_lt (by norm_num)
  have high : √17 < 4.13 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨rule ((9 - √17) / 24) ((5 - √17) / 24), fun x hx => ?_⟩
  refine rule_le ?_ ?_ ?_ ?_ ?_ ?_ hx <;> nlinarith

end Upper

section Lower

/-- Six signs: `a` gives the first member of each pair and `b` the second. -/
def signs (a b : Coins) : Member → ℝ := fun j =>
  boolSign (if j.2 then ![a.1, a.2.1, a.2.2] j.1 else ![b.1, b.2.1, b.2.2] j.1)

theorem abs_signs_le (a b : Coins) (j : Member) : |signs a b j| ≤ 1 := by
  simp [signs, abs_boolSign]

/-- **No weighting is better.** For every weighting some numbers between `-1` and `1` give an error
of at least `(2 - √3) / 2`. Six ones or six numbers with mixed pairs are enough. -/
theorem le_weighting_error (w : (ω : Coins) → shown ω → ℝ) :
    ∃ x : Member → ℝ, (∀ i, |x i| ≤ 1) ∧ (2 - √3) / 2 ≤ pairsError (weighting w) x := by
  classical
  have root : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have low : 1.73 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have high : √3 < 1.74 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  let W : Coins → Member → ℝ := fun ω j => if h : j ∈ shown ω then w ω ⟨j, h⟩ else 0
  let L : Coins → (Member → ℝ) → ℝ := fun ω x => W ω (0, ω.1) * x (0, ω.1) +
    W ω (1, ω.2.1) * x (1, ω.2.1) + W ω (2, ω.2.2) * x (2, ω.2.2) - ∑ i, 1 / 6 * x i
  have error (x : Member → ℝ) : pairsError (weighting w) x = ∑ ω, 1 / 8 * L ω x ^ 2 := by
    simp only [pairsError, samplingError, expectation]
    refine Fintype.sum_congr _ _ fun ω => ?_
    have : ∑ j : shown ω, w ω j * x j = ∑ j ∈ shown ω, W ω j * x j := by
      rw [← sum_coe_sort (shown ω) fun j => W ω j * x j]
      refine Fintype.sum_congr _ _ fun j => ?_
      simp [W]
    simp only [weighting, fairCoins, L]
    rw [this, sum_shown]
  let one := signs (true, true, true) (true, true, true)
  let m₁ := signs (true, true, true) (false, false, false)
  let m₂ := signs (true, false, false) (false, true, true)
  let m₃ := signs (false, true, false) (true, false, true)
  let m₄ := signs (false, false, true) (true, true, false)
  have draw (ω : Coins) : (2 - √3) / 2 ≤ (√3 - 1) / 2 * L ω one ^ 2 +
      (3 - √3) / 8 * (L ω m₁ ^ 2 + L ω m₂ ^ 2 + L ω m₃ ^ 2 + L ω m₄ ^ 2) := by
    have forms (u₁ u₂ u₃ : ℝ) : (2 - √3) / 2 ≤ (√3 - 1) / 2 * (u₁ + u₂ + u₃ - 1) ^ 2 +
        (3 - √3) / 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) := by
      have gap : (√3 - 1) / 2 * (u₁ + u₂ + u₃ - 1) ^ 2 +
          (3 - √3) / 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2) - (2 - √3) / 2 =
          √3 / 3 * (u₁ + u₂ + u₃ - (3 - √3) / 2) ^ 2 +
            (3 - √3) / 6 * ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₁ - u₃) ^ 2) := by
        linear_combination (-(√3 + 4 * u₁ + 4 * u₂ + 4 * u₃ - 6) / 12) * root
      have : 0 ≤ (3 - √3) / 6 := by linarith
      have : 0 ≤ √3 / 3 * (u₁ + u₂ + u₃ - (3 - √3) / 2) ^ 2 +
          (3 - √3) / 6 * ((u₁ - u₂) ^ 2 + (u₂ - u₃) ^ 2 + (u₁ - u₃) ^ 2) := by positivity
      linarith
    refine (forms (W ω (0, ω.1)) (W ω (1, ω.2.1)) (W ω (2, ω.2.2))).trans_eq ?_
    obtain ⟨_ | _, _ | _, _ | _⟩ := ω <;>
      norm_num [L, one, m₁, m₂, m₃, m₄, signs, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring
  by_contra! small
  have total := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Coins)) => draw ω
  have h₀ := small one (abs_signs_le _ _)
  have h₁ := small m₁ (abs_signs_le _ _)
  have h₂ := small m₂ (abs_signs_le _ _)
  have h₃ := small m₃ (abs_signs_le _ _)
  have h₄ := small m₄ (abs_signs_le _ _)
  rw [error, ← mul_sum] at h₀ h₁ h₂ h₃ h₄
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const] at total
  norm_num at total
  nlinarith

/-- The kind of a population of six signs. Kind `1`: all six signs are equal. Kind `2`: two pairs
are equal, with one common sign, and the third pair is mixed. Kind `3`: all three pairs are mixed.
All others have kind `0`. -/
def kind (a b : Coins) : ℕ :=
  if a = b then if a.1 = a.2.1 ∧ a.1 = a.2.2 then 1 else 0
  else if a.1 ≠ b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2 then 3
  else if a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.1 = a.2.1 ∨ a.1 = b.1 ∧ a.2.2 = b.2.2 ∧ a.1 = a.2.2 ∨
    a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 ∧ a.2.1 = a.2.2 then 2 else 0

/-- The hardest random population. With `q = 1 / 2 - 1 / √17` the two populations of kind `1` have
probability `(1 - 3 * q) / 2` each, the twelve of kind `2` have `q / 12` each, and the eight of kind
`3` have `q / 4` each. -/
def prior (z : Coins × Coins) : ℝ :=
  match kind z.1 z.2 with
  | 1 => (6 * √17 - 17) / 68
  | 2 => (17 - 2 * √17) / 408
  | 3 => (17 - 2 * √17) / 136
  | _ => 0

/-- The sum of three signs. -/
def total (a : Coins) : ℝ := boolSign a.1 + boolSign a.2.1 + boolSign a.2.2

theorem prior_nonneg (z : Coins × Coins) : 0 ≤ prior z := by
  have low : 4.12 < √17 := lt_sqrt_of_sq_lt (by norm_num)
  have high : √17 < 4.13 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold prior
  split <;> linarith

theorem sum_prior : ∑ z, prior z = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prior, kind]
  norm_num
  ring

/-- **The best answer for one draw.** For the hardest random population every guess `g` of the mean
from three seen signs `z.1` has a mean squared error of at least `(21 - 4 * √17) / 36`. -/
theorem le_prior_error (g : Coins → ℝ) :
    (21 - 4 * √17) / 36 ≤ ∑ z, prior z * (g z.1 - (total z.1 + total z.2) / 6) ^ 2 := by
  have root : √17 ^ 2 = 17 := sq_sqrt (by norm_num)
  have low : 4.12 < √17 := lt_sqrt_of_sq_lt (by norm_num)
  have high : √17 < 4.13 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have equal (u : ℝ) : 1 / 4 - 31 / 612 * √17 ≤ (6 * √17 - 17) / 68 * (u - 1) ^ 2 +
      (17 - 2 * √17) / 136 * (u - 2 / 3) ^ 2 + (17 - 2 * √17) / 136 * u ^ 2 := by
    have gap : (6 * √17 - 17) / 68 * (u - 1) ^ 2 + (17 - 2 * √17) / 136 * (u - 2 / 3) ^ 2 +
        (17 - 2 * √17) / 136 * u ^ 2 - (1 / 4 - 31 / 612 * √17) =
        √17 / 17 * (u - (8 - √17) / 6) ^ 2 := by
      linear_combination (-(12 * u + √17 - 16) / 612) * root
    have : 0 ≤ √17 / 17 * (u - (8 - √17) / 6) ^ 2 := by positivity
    linarith
  have other (u : ℝ) : (17 - 2 * √17) / 1224 ≤
      (17 - 2 * √17) / 408 * (u - 2 / 3) ^ 2 + (17 - 2 * √17) / 136 * u ^ 2 := by
    have := mul_nonneg (by linarith : 0 ≤ (17 - 2 * √17) / 102) (sq_nonneg (u - 1 / 6))
    linarith
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, prior, kind, total]
  norm_num
  have := equal (g (true, true, true))
  have := equal (-g (false, false, false))
  have := other (g (true, true, false))
  have := other (g (true, false, true))
  have := other (g (false, true, true))
  have := other (-g (true, false, false))
  have := other (-g (false, true, false))
  have := other (-g (false, false, true))
  linarith

/-- The signs that the coins `ω` show, if `a` gives the first and `b` the second members. -/
def pick (ω a b : Coins) : Coins :=
  (if ω.1 then a.1 else b.1, if ω.2.1 then a.2.1 else b.2.1, if ω.2.2 then a.2.2 else b.2.2)

theorem pick_pick (ω a b : Coins) : pick ω (pick ω a b) (pick ω b a) = a := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := ω <;> rfl

/-- The populations in terms of the seen and the unseen signs. -/
def swap (ω : Coins) : Coins × Coins ≃ Coins × Coins :=
  Function.Involutive.toPerm (fun z => (pick ω z.1 z.2, pick ω z.2 z.1)) fun z => by
    simp [pick_pick]

theorem kind_pick : ∀ ω a b : Coins, kind (pick ω a b) (pick ω b a) = kind a b := by
  decide

theorem total_pick (ω a b : Coins) :
    total (pick ω a b) + total (pick ω b a) = total a + total b := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := ω <;> simp only [total, pick] <;> norm_num <;> ring

/-- **No method is better.** For every method some numbers between `-1` and `1` give an error of at
least `(21 - 4 * √17) / 36`. -/
theorem le_method_error (Q : Method fun ω => ↥(shown ω)) :
    ∃ x : Member → ℝ, (∀ i, |x i| ≤ 1) ∧ (21 - 4 * √17) / 36 ≤ pairsError Q x := by
  let g : Coins → Coins → ℝ := fun ω y => Q ω fun j => boolSign (![y.1, y.2.1, y.2.2] j.1.1)
  have answer (ω a b : Coins) : Q ω (fun j => signs a b j) = g ω (pick ω a b) := by
    simp only [g]
    congr 1
    funext ⟨j, hj⟩
    simp only [shown, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [signs, pick]
  have mean (a b : Coins) : ∑ i, 1 / 6 * signs a b i = (total a + total b) / 6 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, signs, total]
    norm_num
    ring
  have average : (21 - 4 * √17) / 36 ≤
      ∑ z : Coins × Coins, prior z * pairsError Q (signs z.1 z.2) :=
    calc (21 - 4 * √17) / 36 = ∑ _ω : Coins, 1 / 8 * ((21 - 4 * √17) / 36) := by
          rw [sum_const]
          norm_num
          ring
      _ ≤ ∑ ω, 1 / 8 * ∑ z, prior z * (g ω z.1 - (total z.1 + total z.2) / 6) ^ 2 :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (le_prior_error (g ω)) (by norm_num)
      _ = ∑ ω, 1 / 8 * ∑ z : Coins × Coins,
            prior z * (g ω (pick ω z.1 z.2) - (total z.1 + total z.2) / 6) ^ 2 := by
          refine Fintype.sum_congr _ _ fun ω => congrArg _
            (Fintype.sum_equiv (swap ω) _ _ fun z => ?_).symm
          change _ = prior (pick ω z.1 z.2, pick ω z.2 z.1) *
            (g ω (pick ω z.1 z.2) - (total (pick ω z.1 z.2) + total (pick ω z.2 z.1)) / 6) ^ 2
          rw [total_pick, prior, prior, kind_pick]
      _ = ∑ z : Coins × Coins, prior z * pairsError Q (signs z.1 z.2) := by
          simp only [pairsError, samplingError, expectation, fairCoins, answer, mean, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ => sum_congr rfl fun ω _ => by ring
  by_contra! small
  have less : ∑ z : Coins × Coins, prior z * pairsError Q (signs z.1 z.2) <
      ∑ z, prior z * ((21 - 4 * √17) / 36) := by
    refine sum_lt_sum (fun z _ => mul_le_mul_of_nonneg_left (small _ (abs_signs_le _ _)).le
      (prior_nonneg z)) ⟨((true, true, true), (true, true, true)), mem_univ _, ?_⟩
    refine mul_lt_mul_of_pos_left (small _ (abs_signs_le _ _)) ?_
    have low : 4.12 < √17 := lt_sqrt_of_sq_lt (by norm_num)
    simp only [prior, kind]
    norm_num
    linarith
  rw [← sum_mul, sum_prior, one_mul] at less
  exact absurd average (not_le.2 less)

end Lower

/-- **The best weighting is not the best method.** One method has this property: every weighting has
an error at some numbers that is more than `1.069` times the error of the method at all numbers. So
no constant up to `1.069` can replace `π / 2` in `WeightingWithinHalfPi`. -/
theorem exists_method_beating_every_weighting : ∃ Q : Method fun ω => ↥(shown ω),
    ∀ w : (ω : Coins) → shown ω → ℝ, ∃ x : Member → ℝ, (∀ i, |x i| ≤ 1) ∧
      ∀ y : Member → ℝ, (∀ i, |y i| ≤ 1) →
        1.069 * pairsError Q y < pairsError (weighting w) x := by
  obtain ⟨Q, hQ⟩ := method_error_le
  refine ⟨Q, fun w => ?_⟩
  obtain ⟨x, hx, large⟩ := le_weighting_error w
  refine ⟨x, hx, fun y hy => ?_⟩
  have low : 4.123 < √17 := lt_sqrt_of_sq_lt (by norm_num)
  have high : √3 < 1.7321 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  linarith [hQ y hy]

end

end WeightedMeans.Statistics.Estimation.Examples.ThreePairs
