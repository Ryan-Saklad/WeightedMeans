module

public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Foundations.Probability.Uniform
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import WeightedMeans.Foundations.Decision.UniformExpectation
import WeightedMeans.Foundations.Probability.Hoeffding
import WeightedMeans.Foundations.Probability.SignSums
import WeightedMeans.Foundations.Probability.SumVariance
import WeightedMeans.Foundations.Probability.TotalVariationTests
import WeightedMeans.Foundations.Probability.UniformLaws
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section

/-! # The factor `π / 2` cannot be lowered

The best weighted sum of the seen numbers has a worst error of at most `π / 2` times the worst error
of any other method. No smaller factor is right, not even for the plain mean of numbers between `-1`
and `1`.

**The example.** The population consists of all lists of `r` signs, so it has `2 ^ r` units. The
draw names a place in the list. It shows the numbers of all units with the sign `-1` at this place,
and `m` random numbers out of the other half (`seenHalf`). The mean of all numbers is the mean of
the seen half plus half of the difference between the two halves. This second part is the
`imbalance` at the place. It is also the mean of the numbers times the signs at the place. It has to
be found from the `m` numbers.

**Every weighting** has a worst error of at least
`(1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2` (`exists_samplingError_weighting_ge`). This is
nearly `1 / r` if `r` is large and `m` is much smaller than `r`. Let the number of each unit be its
sign at a fixed place. Then the imbalance is `1` at this place, and the draw names this place with
the chance `1 / r`. If the weights of the `m` numbers are small in total, the weighting misses this
imbalance. If they are large in total, the error is large for numbers that are random signs.

**A method that looks at the size of the imbalance** is better (`halfMethod`). It estimates the
imbalance from the `m` numbers and moves the estimate towards zero by `t`. So a small imbalance is
ignored, and a large one is found. The imbalances at all places are the coefficients of the numbers
at `r` orthogonal functions. If they are all small, then the sum of their squares is at most about
`2 / π`, because a sum with many random signs is nearly normal
(`expectation_uniformVec_abs_sign_sum_le`). So the error is at most `(2 / π + 4 * t) / r` plus a
small term (`samplingError_halfMethod_le`).

Both bounds hold for all sizes. For `r = n ^ 4` and `m = n ^ 2` the ratio of the two errors comes
close to `π / 2` if `n` is large (`weightingHalfPiIsSharp`).

**Random outcomes.** Now `k` random outcomes between `-1` and `1` are seen for each shown unit, and
the mean of all `2 ^ r` expected outcomes is wanted. The method uses the first outcome of each shown
unit. It is nearly as good as before, because the mean of so many independent outcomes has little
noise (`outcomeError_halfMethod_le`). A weighting gains nothing from `k` outcomes that are always
the same. So the factor `π / 2` cannot be lowered for random outcomes either
(`weightingHalfPiIsSharpOutcomes`).
-/

namespace WeightedMeans.Statistics.Estimation

open Finset WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision
  WeightedMeans.Foundations.Probability Real

noncomputable section

/-! ### The population, the draw and the method -/

section Construction

variable {r m : ℕ}

/-- What the draw `ω` shows. The population consists of all lists of `r` signs. The draw names a
place `ω.1` in the list and `m` units `ω.2 l`. It shows every unit with the sign `-1` at this place.
It also shows the units `ω.2 l` after the sign at this place has been set to `+1`. -/
def seenHalf (ω : Fin r × (Fin m → Fin r → Bool)) : Finset (Fin r → Bool) :=
  (univ.filter fun u => u ω.1 = false) ∪ univ.image fun l => Function.update (ω.2 l) ω.1 true

theorem update_false_mem_seenHalf (ω : Fin r × (Fin m → Fin r → Bool)) (u : Fin r → Bool) :
    Function.update u ω.1 false ∈ seenHalf ω :=
  mem_union_left _ (by simp)

theorem update_true_mem_seenHalf (ω : Fin r × (Fin m → Fin r → Bool)) (l : Fin m) :
    Function.update (ω.2 l) ω.1 true ∈ seenHalf ω :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ l))

/-- The number `D` moved towards zero by `t`. It is zero if `|D| ≤ t`. -/
def towardsZero (t D : ℝ) : ℝ := max (D - t) 0 + min (D + t) 0

/-- The method for the mean. The mean is the mean of the half that is seen plus half of the
difference between the two halves. The method estimates this second part from the `m` units and
moves the estimate towards zero by `t`. -/
def halfMethod (t : ℝ) : Method fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) :=
  fun ω y =>
    let low := expectation (uniformVec (Fin r → Bool)) fun u =>
      y ⟨Function.update u ω.1 false, update_false_mem_seenHalf ω u⟩
    let high := (∑ l, y ⟨Function.update (ω.2 l) ω.1 true, update_true_mem_seenHalf ω l⟩) / m
    low + towardsZero t ((high - low) / 2)

/-- The mean of the numbers times the signs at place `i`. It is half of the difference between the
means of the two halves. -/
def imbalance (x : (Fin r → Bool) → ℝ) (i : Fin r) : ℝ :=
  expectation (uniformVec (Fin r → Bool)) fun u => x u * boolSign (u i)

end Construction

/-! ### The error of the method -/

section Upper

variable {r m : ℕ}

private theorem expectation_split (i : Fin r) (f : (Fin r → Bool) → ℝ) :
    expectation (uniformVec (Fin r → Bool)) f =
      (expectation (uniformVec (Fin r → Bool)) (fun u => f (Function.update u i true)) +
        expectation (uniformVec (Fin r → Bool)) fun u => f (Function.update u i false)) / 2 := by
  have h : expectation (tensor fun _ : Fin r => uniformVec Bool)
      (meanOver (fun _ => uniformVec Bool) i f) =
        expectation (tensor fun _ : Fin r => uniformVec Bool) f :=
    expectation_meanOver isProbVec_uniformVec.sum_eq_one f
  rw [tensor_uniformVec] at h
  rw [← h, ← expectation_add, div_eq_mul_inv, ← expectation_mul_const]
  refine congrArg _ (funext fun u => ?_)
  rw [meanOver, expectation_uniformVec, Fintype.sum_bool, Fintype.card_bool]
  norm_num [div_eq_mul_inv]

private theorem mean_eq_low_add_imbalance (x : (Fin r → Bool) → ℝ) (i : Fin r) :
    expectation (uniformVec (Fin r → Bool)) x =
      expectation (uniformVec (Fin r → Bool)) (fun u => x (Function.update u i false)) +
        imbalance x i := by
  have h1 := expectation_split i x
  have h2 := expectation_split i fun u => x u * boolSign (u i)
  simp only [Function.update_self, boolSign_true, boolSign_false, mul_one, mul_neg] at h2
  rw [show (fun u : Fin r → Bool => -x (Function.update u i false)) =
    fun u => x (Function.update u i false) * -1 from funext fun u => by ring,
    expectation_mul_const] at h2
  rw [imbalance, h2]
  linarith

private theorem high_eq (x : (Fin r → Bool) → ℝ) (i : Fin r) :
    expectation (uniformVec (Fin r → Bool)) (fun u => x (Function.update u i true)) =
      expectation (uniformVec (Fin r → Bool)) (fun u => x (Function.update u i false)) +
        2 * imbalance x i := by
  have h1 := expectation_split i x
  have h2 := mean_eq_low_add_imbalance x i
  linarith

/-- The full mean and the high-half mean are respectively one and two imbalances
above the low-half mean, on a coordinate of the Boolean cube. -/
theorem halfCube_mean_identities (x : (Fin r → Bool) → ℝ) (i : Fin r) :
    let low := expectation (uniformVec (Fin r → Bool)) fun u => x (Function.update u i false)
    let high := expectation (uniformVec (Fin r → Bool)) fun u => x (Function.update u i true)
    expectation (uniformVec (Fin r → Bool)) x = low + imbalance x i ∧
      high = low + 2 * imbalance x i :=
  ⟨mean_eq_low_add_imbalance x i, high_eq x i⟩

private theorem abs_expectation_le [Nonempty (Fin r → Bool)] {f : (Fin r → Bool) → ℝ}
    (hf : ∀ u, |f u| ≤ 1) : |expectation (uniformVec (Fin r → Bool)) f| ≤ 1 := by
  have law : IsProbVec (uniformVec (Fin r → Bool)) := isProbVec_uniformVec
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [← expectation_const_of_sum law.sum_eq_one (-1)]
    exact expectation_mono law.nonneg fun u => (abs_le.1 (hf u)).1
  · rw [← expectation_const_of_sum law.sum_eq_one 1]
    exact expectation_mono law.nonneg fun u => (abs_le.1 (hf u)).2

private theorem abs_imbalance_le {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) (i : Fin r) :
    |imbalance x i| ≤ 1 :=
  abs_expectation_le fun u => by rw [abs_mul, abs_boolSign, mul_one]; exact hx u

/-- The number `e` cut off at `-s` and `s`. -/
private def cut (s e : ℝ) : ℝ := max (-s) (min s e)

private theorem abs_cut_le {s : ℝ} (hs : 0 ≤ s) (e : ℝ) : |cut s e| ≤ s :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem cut_sq_le {s : ℝ} (hs : 0 ≤ s) (e : ℝ) : cut s e ^ 2 ≤ cut s e * e := by
  rcases le_total 0 e with h | h
  · have : cut s e = min s e := max_eq_right (by linarith [le_min hs h])
    rw [this, sq]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (le_min hs h)
  · have : cut s e = max (-s) e := by rw [cut, min_eq_right (h.trans hs)]
    rw [this, sq]
    exact mul_le_mul_of_nonpos_left (le_max_right _ _) (max_le (by linarith) h)

/-- If `D` is close to `e`, then moving `D` towards zero leaves an error of at most the cut value
of `e`. -/
private theorem sq_towardsZero_sub_le {t D e : ℝ} (ht : 0 ≤ t) (h : |D - e| ≤ t) :
    (towardsZero t D - e) ^ 2 ≤ cut (2 * t) e ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h2t : 0 ≤ 2 * t := by linarith
  rcases le_total 0 e with he | he
  · have zero : min (D + t) 0 = 0 := min_eq_right (by linarith)
    have value : cut (2 * t) e = min (2 * t) e := max_eq_right (by linarith [le_min h2t he])
    have up : max (D - t) 0 ≤ e := max_le (by linarith) he
    have low : D - t ≤ max (D - t) 0 := le_max_left _ _
    have pos : 0 ≤ max (D - t) 0 := le_max_right _ _
    rw [towardsZero, zero, add_zero, value, ← neg_sq, neg_sub]
    exact pow_le_pow_left₀ (by linarith) (le_min (by linarith) (by linarith)) 2
  · have zero : max (D - t) 0 = 0 := max_eq_right (by linarith)
    have value : cut (2 * t) e = max (-(2 * t)) e := by rw [cut, min_eq_right (he.trans h2t)]
    have up : e ≤ min (D + t) 0 := le_min (by linarith) he
    have low : min (D + t) 0 ≤ D + t := min_le_left _ _
    have neg : min (D + t) 0 ≤ 0 := min_le_right _ _
    rw [towardsZero, zero, zero_add, value, ← neg_sq (max _ _)]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    rw [le_neg]
    exact max_le (by linarith) (by linarith)

private theorem abs_towardsZero_le {t : ℝ} (ht : 0 ≤ t) (D : ℝ) : |towardsZero t D| ≤ |D| := by
  rcases le_total 0 D with h | h
  · rw [towardsZero, min_eq_right (by linarith : 0 ≤ D + t), add_zero, abs_of_nonneg h,
      abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) h
  · rw [towardsZero, max_eq_right (by linarith : D - t ≤ 0), zero_add, abs_of_nonpos h,
      abs_of_nonpos (min_le_right _ _), neg_le_neg_iff]
    exact le_min (by linarith) h

/-- The imbalances of numbers between `-1` and `1`, cut off at `2 * t`, have a small sum of
squares. -/
private theorem sum_cut_sq_le {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hd' : d ≤ 1)
    {x p : (Fin r → Bool) → ℝ}
    (hp : ∀ u z, x u * z ≤ (1 - d) * |z| + (d / 2) * (z ^ 2 + p u)) :
    ∑ i, cut (2 * t) (imbalance x i) ^ 2 ≤
      (1 - d) * (2 / π) + 4 * t + d * expectation (uniformVec _) p := by
  let f (i : Fin r) : ℝ := cut (2 * t) (imbalance x i)
  let W (u : Fin r → Bool) : ℝ := ∑ i, f i * boolSign (u i)
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, f i ^ 2 := ⟨_, rfl⟩
  have T_nonneg : 0 ≤ T := by rw [hT]; exact sum_nonneg fun i _ => sq_nonneg _
  have first : expectation (uniformVec _) (fun u => |W u|) ≤ √(2 / π) * √T + 2 * t := by
    rw [hT]
    exact expectation_uniformVec_abs_sign_sum_le f (by linarith)
      fun i => abs_cut_le (by linarith) _
  have second : expectation (uniformVec _) (fun u => W u ^ 2) = T := by
    rw [hT]
    exact expectation_uniformVec_sign_sum_sq f
  have product : T ≤ (1 - d) * (√(2 / π) * √T + 2 * t) +
      (d / 2) * (T + expectation (uniformVec _) p) := by
    calc T ≤ ∑ i, f i * imbalance x i := by
          rw [hT]
          exact sum_le_sum fun i _ => cut_sq_le (by linarith) _
      _ = expectation (uniformVec _) fun u => x u * W u := by
          simp only [imbalance, ← expectation_const_mul]
          rw [← expectation_sum]
          refine congrArg _ (funext fun u => ?_)
          dsimp only [W]
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ expectation (uniformVec _) (fun u =>
          (1 - d) * |W u| + (d / 2) * (W u ^ 2 + p u)) :=
            expectation_mono isProbVec_uniformVec.nonneg fun u => hp u _
      _ ≤ _ := by
          rw [expectation_add, expectation_const_mul, expectation_const_mul, expectation_add, second]
          exact add_le_add (mul_le_mul_of_nonneg_left first (sub_nonneg.mpr hd')) le_rfl
  have root : 2 * (√(2 / π) * √T) ≤ 2 / π + T := by
    have h := two_mul_le_add_sq √(2 / π) √T
    rw [sq_sqrt (by positivity), sq_sqrt T_nonneg] at h
    simpa only [mul_assoc] using h
  change ∑ i, f i ^ 2 ≤ _
  rw [← hT]
  linarith only [product, mul_le_mul_of_nonneg_left root (sub_nonneg.mpr hd'), mul_nonneg hd ht]

private theorem samplingError_halfMethod_le_cut {t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) :
    samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) x ≤
      (∑ i, cut (2 * t) (imbalance x i) ^ 2) / r + 8 * exp (-2 * m * t ^ 2) := by
  have cube : IsProbVec (uniformVec (Fin r → Bool)) := isProbVec_uniformVec
  have tuples : IsProbVec (uniformVec (Fin m → Fin r → Bool)) := isProbVec_uniformVec
  -- the error for a fixed place
  have place (i : Fin r) : expectation (uniformVec (Fin m → Fin r → Bool))
      (fun Z => (halfMethod t (i, Z) (fun j => x j) -
        ∑ u, uniformVec (Fin r → Bool) u * x u) ^ 2) ≤
      cut (2 * t) (imbalance x i) ^ 2 + 8 * exp (-2 * m * t ^ 2) := by
    let low := expectation (uniformVec (Fin r → Bool)) fun u => x (Function.update u i false)
    let high := expectation (uniformVec (Fin r → Bool)) fun u => x (Function.update u i true)
    let sample (Z : Fin m → Fin r → Bool) : ℝ := (∑ l, x (Function.update (Z l) i true)) / m
    have bad := eventMass_iid_abs_mean_sub_ge_le (w := uniformVec (Fin r → Bool)) cube
      (g := fun u => x (Function.update u i true)) (lo := -1) (hi := 1)
      (fun u _ => abs_le.1 (hx _)) m (by linarith : 0 ≤ 2 * t)
    rw [tensor_uniformVec] at bad
    have point (Z : Fin m → Fin r → Bool) : (halfMethod t (i, Z) (fun j => x j) -
        ∑ u, uniformVec (Fin r → Bool) u * x u) ^ 2 ≤ cut (2 * t) (imbalance x i) ^ 2 +
          4 * if 2 * t ≤ |sample Z - high| then 1 else 0 := by
      have error : halfMethod t (i, Z) (fun j => x j) - ∑ u, uniformVec (Fin r → Bool) u * x u =
          towardsZero t ((sample Z - low) / 2) - imbalance x i := by
        have := mean_eq_low_add_imbalance x i
        rw [expectation] at this
        rw [this]
        change low + towardsZero t ((sample Z - low) / 2) - (low + imbalance x i) = _
        ring
      have gap : (sample Z - low) / 2 - imbalance x i = (sample Z - high) / 2 := by
        have : high = low + 2 * imbalance x i := high_eq x i
        rw [this]
        ring
      rw [error]
      split_ifs with far
      · have h1 : |towardsZero t ((sample Z - low) / 2)| ≤ 1 := by
          refine (abs_towardsZero_le ht _).trans ?_
          have s1 : |sample Z| ≤ 1 := by
            rw [abs_div, Nat.abs_cast]
            refine div_le_one_of_le₀ ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
            refine (sum_le_sum fun l _ => hx _).trans ?_
            simp
          have s2 : |low| ≤ 1 := abs_expectation_le fun u => hx _
          rw [abs_div, abs_two, div_le_one two_pos]
          exact (abs_sub _ _).trans (by linarith)
        have h2 := abs_imbalance_le hx i
        have h3 : |towardsZero t ((sample Z - low) / 2) - imbalance x i| ≤ 2 :=
          (abs_sub _ _).trans (by linarith)
        have h4 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
        nlinarith [sq_nonneg (cut (2 * t) (imbalance x i))]
      · rw [mul_zero, add_zero]
        refine sq_towardsZero_sub_le ht ?_
        rw [gap, abs_div, abs_two]
        linarith [not_le.1 far]
    calc _ ≤ expectation (uniformVec (Fin m → Fin r → Bool)) (fun Z =>
          cut (2 * t) (imbalance x i) ^ 2 + 4 * if 2 * t ≤ |sample Z - high| then 1 else 0) :=
          expectation_mono tuples.nonneg point
      _ = cut (2 * t) (imbalance x i) ^ 2 + 4 * eventMass (uniformVec (Fin m → Fin r → Bool))
            {Z | 2 * t ≤ |sample Z - high|} := by
          rw [expectation_add, expectation_const_of_sum tuples.sum_eq_one, expectation_const_mul,
            expectation_ite_one_zero]
      _ ≤ cut (2 * t) (imbalance x i) ^ 2 +
            4 * (2 * exp (-2 * m * (2 * t) ^ 2 / (1 - -1) ^ 2)) := by gcongr
      _ = _ := by
          rw [show -2 * (m : ℝ) * (2 * t) ^ 2 / (1 - -1) ^ 2 = -2 * m * t ^ 2 by ring]
          ring
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have places : IsProbVec (uniformVec (Fin r)) := isProbVec_uniformVec
  rw [samplingError, expectation_uniformVec_prod]
  calc _ ≤ expectation (uniformVec (Fin r)) (fun i =>
        cut (2 * t) (imbalance x i) ^ 2 + 8 * exp (-2 * m * t ^ 2)) :=
        expectation_mono places.nonneg place
    _ = (∑ i, cut (2 * t) (imbalance x i) ^ 2) / r + 8 * exp (-2 * m * t ^ 2) := by
        rw [expectation_add, expectation_const_of_sum places.sum_eq_one, expectation_uniformVec_fin]

/-- A finite-sample estimate retaining the interaction of the coefficients
with the population. This avoids charging their energy independently of
other losses on the same population. -/
theorem halfMethod_energy {t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) (m : ℕ) :
    ∃ c : Fin r → ℝ, (∀ i, |c i| ≤ 2 * t) ∧
      (∑ i, c i ^ 2) ≤ expectation (uniformVec _) (fun u => x u * ∑ i, c i * boolSign (u i)) ∧
      r * samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) x ≤
      (∑ i, c i ^ 2) + 8 * r * exp (-2 * m * t ^ 2) := by
  let c (i : Fin r) := cut (2 * t) (imbalance x i)
  refine ⟨c, fun _ => abs_cut_le (by positivity) _, ?_, ?_⟩
  · refine le_trans (b := ∑ i, c i * imbalance x i)
      (sum_le_sum fun _ _ => cut_sq_le (by positivity) _) ?_
    simp only [imbalance, ← expectation_const_mul]
    rw [← expectation_sum]
    refine le_of_eq (congrArg _ (funext fun u => ?_))
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · refine (mul_le_mul_of_nonneg_left (samplingError_halfMethod_le_cut hr ht hx)
      (Nat.cast_nonneg r)).trans ?_
    rw [mul_add, mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
    dsimp only [c]
    exact le_of_eq (by ring)

/-- **Error bound with an extra penalty for the values of the population.**
A quadratic upper bound on each product `x u * z` trades part of the constant `2 / π`
for the mean of `p`. At `d = 0` only the ordinary bound `|x u| ≤ 1` is needed. -/
theorem samplingError_halfMethod_le_of_envelope {t d : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hd' : d ≤ 1) {x p : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1)
    (hp : ∀ u z, x u * z ≤ (1 - d) * |z| + (d / 2) * (z ^ 2 + p u)) :
    samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) x ≤
      ((1 - d) * (2 / π) + 4 * t + d * expectation (uniformVec _) p) / r +
        8 * exp (-2 * m * t ^ 2) := by
  refine (samplingError_halfMethod_le_cut hr ht hx).trans ?_
  have := sum_cut_sq_le ht hd hd' hp
  gcongr

/-- **The error of the method.** For numbers between `-1` and `1` it is at most
`(2 / π + 4 * t) / r` plus a term that is small if `m * t ^ 2` is large. -/
theorem samplingError_halfMethod_le {t : ℝ} (ht : 0 ≤ t) {x : (Fin r → Bool) → ℝ}
    (hx : ∀ u, |x u| ≤ 1) :
    samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) x ≤
      (2 / π + 4 * t) / r + 8 * exp (-2 * m * t ^ 2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [samplingError, expectation]
    simp only [univ_eq_empty, sum_empty]
    positivity
  have envelope (u : Fin r → Bool) (z : ℝ) :
      x u * z ≤ (1 - 0) * |z| + (0 / 2) * (z ^ 2 + 0) := by
    simp only [sub_zero, one_mul, zero_div, zero_mul, add_zero]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hx u)
  simpa using samplingError_halfMethod_le_of_envelope (m := m) (d := 0) (p := fun _ => 0)
    hr ht le_rfl zero_le_one hx envelope

end Upper

/-! ### The error of every weighting -/

section Lower

variable {r m : ℕ}

private theorem expectation_comm {α β : Type*} [Fintype α] [Fintype β] (w : α → ℝ) (z : β → ℝ)
    (f : α → β → ℝ) : expectation w (fun a => expectation z (f a)) =
      expectation z fun b => expectation w fun a => f a b := by
  simp only [expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

private theorem add_sq_le {X Y k l α β : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hX : X ^ 2 ≤ k * α) (hY : Y ^ 2 ≤ l * β) : (X + Y) ^ 2 ≤ (k + l) * (α + β) := by
  have h : 2 * X * Y ≤ k * β + l * α := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (by positivity))
    calc (2 * X * Y) ^ 2 = 4 * (X ^ 2 * Y ^ 2) := by ring
      _ ≤ 4 * (k * α * (l * β)) := by gcongr
      _ ≤ (k * β + l * α) ^ 2 := by nlinarith [sq_nonneg (k * β - l * α)]
  nlinarith

/-- The remainder `v u` is the weight of `x u` minus the wanted coefficient. It is known for the
unseen units. So its sum of squares, its total and its product with the signs at the drawn place
cannot all be small. -/
private theorem remainder_bound (room : 2 * m ≤ 2 ^ r) (ω : Fin r × (Fin m → Fin r → Bool))
    {v : (Fin r → Bool) → ℝ} (unseen : ∀ u ∉ seenHalf ω, v u = -(1 / 2 ^ r)) :
    (1 - 2 * m / 2 ^ r) ^ 2 ≤ (2 * √m + 1 + √r) * (2 * √m * ∑ u, v u ^ 2 + (∑ u, v u) ^ 2 +
      √r * ((∑ u, v u * boolSign (u ω.1)) ^ 2 / r)) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast ω.1.pos
  have size : (Fintype.card (Fin r → Bool) : ℝ) = 2 ^ r := by simp
  let P := univ.image fun l => Function.update (ω.2 l) ω.1 true
  have card : (P.card : ℝ) ≤ m := by
    exact_mod_cast card_image_le.trans (by simp)
  have signs : ∑ u : Fin r → Bool, (boolSign (u ω.1) : ℝ) = 0 := by
    have h := expectation_split ω.1 fun u : Fin r → Bool => (boolSign (u ω.1) : ℝ)
    simp only [Function.update_self, boolSign_true, boolSign_false] at h
    rw [expectation_const_of_sum isProbVec_uniformVec.sum_eq_one,
      expectation_const_of_sum isProbVec_uniformVec.sum_eq_one, expectation_uniformVec, size,
      add_neg_cancel, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right (by positivity)
  have count : ∑ u, v u + ∑ u, v u * boolSign (u ω.1) =
      2 * ∑ u ∈ P, v u + 2 * P.card / 2 ^ r - 1 := by
    have left : ∑ u, (v u + 1 / 2 ^ r) * (1 + boolSign (u ω.1)) =
        ∑ u, v u + ∑ u, v u * boolSign (u ω.1) + 1 := by
      calc _ = ∑ u, (v u + v u * boolSign (u ω.1) + 1 / 2 ^ r +
            1 / 2 ^ r * boolSign (u ω.1)) := sum_congr rfl fun u _ => by ring
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, signs, mul_zero,
              add_zero, sum_const, card_univ, nsmul_eq_mul, size]
            field_simp
    have right : ∑ u, (v u + 1 / 2 ^ r) * (1 + boolSign (u ω.1)) =
        ∑ u ∈ P, (v u + 1 / 2 ^ r) * 2 := by
      rw [← sum_subset (subset_univ P)]
      · refine sum_congr rfl fun u hu => ?_
        obtain ⟨l, _, rfl⟩ := mem_image.1 hu
        rw [Function.update_self, boolSign_true, one_add_one_eq_two]
      · intro u _ hu
        cases h : u ω.1 with
        | false => simp
        | true =>
          rw [unseen u fun hu' => ?_]
          · ring
          · rcases mem_union.1 hu' with h' | h'
            · simp [h] at h'
            · exact hu h'
    have sum : ∑ u ∈ P, (v u + 1 / 2 ^ r) * 2 = 2 * ∑ u ∈ P, v u + 2 * P.card / 2 ^ r := by
      rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul]
      ring
    linarith
  have seen : (2 * ∑ u ∈ P, v u) ^ 2 ≤ 2 * √m * (2 * √m * ∑ u, v u ^ 2) := by
    calc _ = 4 * (∑ u ∈ P, v u) ^ 2 := by ring
      _ ≤ 4 * (P.card * ∑ u ∈ P, v u ^ 2) := by gcongr; exact sq_sum_le_card_mul_sum_sq
      _ ≤ 4 * (m * ∑ u, v u ^ 2) := by
          gcongr
          exact subset_univ P
      _ = 4 * (√m ^ 2 * ∑ u, v u ^ 2) := by rw [sq_sqrt (Nat.cast_nonneg m)]
      _ = _ := by ring
  have total : (-∑ u, v u) ^ 2 ≤ 1 * (∑ u, v u) ^ 2 := by rw [neg_sq, one_mul]
  have product : (-∑ u, v u * boolSign (u ω.1)) ^ 2 ≤
      √r * (√r * ((∑ u, v u * boolSign (u ω.1)) ^ 2 / r)) := by
    rw [neg_sq, ← mul_assoc, mul_self_sqrt hr.le, mul_div_cancel₀ _ hr.ne']
  have squares : 0 ≤ ∑ u, v u ^ 2 := sum_nonneg fun u _ => sq_nonneg _
  have bound := add_sq_le (by positivity) (by positivity) (by positivity) (by positivity)
    (add_sq_le (by positivity) (by positivity) (by positivity) (by positivity) seen total) product
  refine le_trans ?_ bound
  rw [show 2 * ∑ u ∈ P, v u + -∑ u, v u + -∑ u, v u * boolSign (u ω.1) =
    1 - 2 * P.card / 2 ^ r by linarith]
  have half : 2 * (m : ℝ) / 2 ^ r ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast room
  have : 2 * (P.card : ℝ) / 2 ^ r ≤ 2 * m / 2 ^ r := by gcongr
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- **The error of every weighting.** For some numbers `1` and `-1` it is at least the given
fraction. The fraction is close to `1 / r` if `r` is large and `m` is much smaller than `r`. -/
theorem exists_samplingError_weighting_ge (hr : 0 < r) (room : 2 * m ≤ 2 ^ r)
    (w : (ω : Fin r × (Fin m → Fin r → Bool)) → seenHalf ω → ℝ) :
    ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
      (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 ≤
        samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
          (fun _ => uniformVec (Fin r → Bool)) (weighting w) x := by
  by_contra! small
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 := ⟨_, rfl⟩
  rw [← hL] at small
  have large : (1 - 2 * m / 2 ^ r) ^ 2 = (2 * √m + 1 + √r) * (2 * √m * L + L + √r * L) := by
    have : 0 < 1 + √r + 2 * √m := by positivity
    rw [hL]
    field_simp
    ring
  let p := uniformVec (Fin r × (Fin m → Fin r → Bool))
  have law : IsProbVec p := isProbVec_uniformVec
  let v (ω : Fin r × (Fin m → Fin r → Bool)) (u : Fin r → Bool) : ℝ :=
    (if h : u ∈ seenHalf ω then w ω ⟨u, h⟩ else 0) - uniformVec (Fin r → Bool) u
  have error (x : (Fin r → Bool) → ℝ) : samplingError p seenHalf
      (fun _ => uniformVec (Fin r → Bool)) (weighting w) x =
        expectation p fun ω => (∑ u, v ω u * x u) ^ 2 := by
    refine congrArg _ (funext fun ω => congrArg (· ^ 2) ?_)
    let F (u : Fin r → Bool) : ℝ := (if h : u ∈ seenHalf ω then w ω ⟨u, h⟩ else 0) * x u
    have weights : ∑ j : seenHalf ω, w ω j * x j = ∑ u, F u := by
      calc _ = ∑ j : seenHalf ω, F j :=
            sum_congr rfl fun j _ => by simp only [F, dite_eq_left j.2]
        _ = ∑ u ∈ seenHalf ω, F u := sum_coe_sort (seenHalf ω) F
        _ = ∑ u, F u := sum_subset (subset_univ _) fun u _ hu => by
              simp only [F, dite_eq_right hu, zero_mul]
    simp only [weighting, v, sub_mul, sum_sub_distrib]
    rw [weights]
  -- numbers that are all `1`
  have total : expectation p (fun ω => (∑ u, v ω u) ^ 2) < L := by
    have h := small (fun _ => 1) fun _ => abs_one
    rw [error] at h
    simpa only [mul_one] using h
  -- numbers that are random signs
  have squares : expectation p (fun ω => ∑ u, v ω u ^ 2) ≤ L := by
    calc _ = expectation p fun ω => expectation (uniformVec ((Fin r → Bool) → Bool))
          fun s => (∑ u, v ω u * boolSign (s u)) ^ 2 := by
          simp only [expectation_uniformVec_sign_sum_sq]
      _ = expectation (uniformVec ((Fin r → Bool) → Bool)) fun s =>
          expectation p fun ω => (∑ u, v ω u * boolSign (s u)) ^ 2 := expectation_comm _ _ _
      _ ≤ expectation (uniformVec ((Fin r → Bool) → Bool)) fun _ => L := by
          refine expectation_mono isProbVec_uniformVec.nonneg fun s => ?_
          rw [← error fun u => boolSign (s u)]
          exact (small _ fun u => abs_boolSign _).le
      _ = L := expectation_const_of_sum isProbVec_uniformVec.sum_eq_one L
  -- numbers that are the signs at a random place
  have product : expectation p (fun ω => (∑ u, v ω u * boolSign (u ω.1)) ^ 2 / r) ≤ L := by
    calc _ ≤ expectation p fun ω => expectation (uniformVec (Fin r))
          fun k => (∑ u, v ω u * boolSign (u k)) ^ 2 := by
          refine expectation_mono law.nonneg fun ω => ?_
          rw [expectation_uniformVec_fin]
          exact div_le_div_of_nonneg_right
            (single_le_sum (f := fun k => (∑ u, v ω u * boolSign (u k)) ^ 2)
              (fun _ _ => sq_nonneg _) (mem_univ ω.1)) (Nat.cast_nonneg r)
      _ = expectation (uniformVec (Fin r)) fun k =>
          expectation p fun ω => (∑ u, v ω u * boolSign (u k)) ^ 2 := expectation_comm _ _ _
      _ ≤ expectation (uniformVec (Fin r)) fun _ => L := by
          refine expectation_mono isProbVec_uniformVec.nonneg fun k => ?_
          rw [← error fun u => boolSign (u k)]
          exact (small _ fun u => abs_boolSign _).le
      _ = L := expectation_const_of_sum isProbVec_uniformVec.sum_eq_one L
  -- the three mean errors cannot all be below the bound
  have mean : (1 - 2 * m / 2 ^ r) ^ 2 ≤ (2 * √m + 1 + √r) *
      (2 * √m * expectation p (fun ω => ∑ u, v ω u ^ 2) +
        expectation p (fun ω => (∑ u, v ω u) ^ 2) +
          √r * expectation p (fun ω => (∑ u, v ω u * boolSign (u ω.1)) ^ 2 / r)) := by
    calc _ = expectation p fun _ => (1 - 2 * (m : ℝ) / 2 ^ r) ^ 2 :=
          (expectation_const_of_sum law.sum_eq_one _).symm
      _ ≤ expectation p fun ω => (2 * √m + 1 + √r) * (2 * √m * ∑ u, v ω u ^ 2 +
            (∑ u, v ω u) ^ 2 + √r * ((∑ u, v ω u * boolSign (u ω.1)) ^ 2 / r)) :=
          expectation_mono law.nonneg fun ω => remainder_bound room ω fun u hu => by simp [v, hu]
      _ = _ := by
          rw [expectation_const_mul, expectation_add, expectation_add, expectation_const_mul,
            expectation_const_mul]
  rw [large] at mean
  have h1 := mul_le_mul_of_nonneg_left squares (by positivity : 0 ≤ 2 * √(m : ℝ))
  have h2 := mul_le_mul_of_nonneg_left product (sqrt_nonneg (r : ℝ))
  exact (mul_lt_mul_of_pos_left (by linarith) (by positivity)).not_ge mean

end Lower

/-! ### Large populations -/

section Large

open MeasureTheory

variable {r m : ℕ}

theorem measurable_halfMethod (t : ℝ) (ω : Fin r × (Fin m → Fin r → Bool)) :
    Measurable (halfMethod t ω) := by
  unfold halfMethod towardsZero expectation
  fun_prop

open Filter Topology in
/-- **Large populations.** For every `c` below `π / 2` there are sizes `r` and `m` and a distance
`t` at which the bound for every weighting is larger than `c` times the bound for the method. The
bound for the method already contains the noise of random outcomes. -/
theorem exists_halfMethod_sizes {c' : ℝ} (hc' : c' < π / 2) :
    ∃ (r m : ℕ) (t : ℝ), 0 < r ∧ 2 * m ≤ 2 ^ r ∧ 0 ≤ t ∧
      c' * (√((2 / π + 4 * t) / r + 8 * exp (-2 * m * t ^ 2)) + √(1 / 2 ^ r)) ^ 2 <
        (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 := by
  -- a nonnegative factor
  obtain ⟨c, hc⟩ : ∃ c, c = max c' 0 := ⟨_, rfl⟩
  have c_nonneg : 0 ≤ c := by rw [hc]; exact le_max_right _ _
  have c_lt : c < π / 2 := by rw [hc]; exact max_lt hc' (by positivity)
  have pos := pi_pos
  -- the distance by which the method moves its estimate
  obtain ⟨t, ht⟩ : ∃ t, t = (1 - c * (2 / π)) / 20 := ⟨_, rfl⟩
  have t_pos : 0 < t := by
    have : c * (2 / π) < 1 := by
      rw [mul_div_assoc', div_lt_one pos]
      linarith
    rw [ht]
    linarith
  have gap : c * (√(2 / π + 4 * t + 8 * 0) + √0) ^ 2 < 1 := by
    have : c * t ≤ 2 * t := mul_le_mul_of_nonneg_right (by linarith [pi_le_four]) t_pos.le
    have : c * (2 / π) = 1 - 20 * t := by rw [ht]; ring
    rw [sqrt_zero, add_zero, mul_zero, add_zero, sq_sqrt (by positivity)]
    nlinarith
  -- both bounds times `r = n ^ 4`, for `m = n ^ 2`
  let q := exp (-2 * t ^ 2)
  have q_lt : |q| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    have : 0 < t ^ 2 := by positivity
    linarith
  have half_lt : |(1 / 2 : ℝ)| < 1 := by norm_num [abs_of_pos]
  have upper : Tendsto (fun n : ℕ => c * (√(2 / π + 4 * t + 8 * (((n ^ 2 : ℕ) : ℝ) ^ 2 *
      q ^ n ^ 2)) + √(((n ^ 4 : ℕ) : ℝ) ^ 1 * (1 / 2) ^ n ^ 4)) ^ 2) atTop
      (𝓝 (c * (√(2 / π + 4 * t + 8 * 0) + √0) ^ 2)) :=
    ((((tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 q_lt).comp
      (tendsto_pow_atTop two_ne_zero) |>.const_mul 8 |>.const_add _).sqrt.add
        ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 half_lt).comp
          (tendsto_pow_atTop four_ne_zero)).sqrt).pow 2).const_mul c
  have inv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lower : Tendsto (fun n : ℕ => (1 - 2 * (n : ℝ)⁻¹ ^ 2) ^ 2 /
      (1 + 2 * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2) ^ 2) atTop
      (𝓝 ((1 - 2 * 0 ^ 2) ^ 2 / (1 + 2 * 0 + 0 ^ 2) ^ 2)) :=
    (((inv.pow 2).const_mul 2).const_sub 1 |>.pow 2).div
      (((inv.const_mul 2).const_add 1).add (inv.pow 2) |>.pow 2) (by norm_num)
  rw [show (1 - 2 * 0 ^ 2) ^ 2 / (1 + 2 * 0 + 0 ^ 2) ^ 2 = (1 : ℝ) by norm_num] at lower
  obtain ⟨n, less, two_le⟩ := ((upper.eventually_lt lower gap).and (eventually_ge_atTop 2)).exists
  have n_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have wide : n ^ 4 ≤ 2 ^ n ^ 4 := Nat.lt_two_pow_self.le
  have room : 2 * n ^ 2 ≤ 2 ^ n ^ 4 := by
    refine le_trans ?_ wide
    calc 2 * n ^ 2 ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n ^ 4 := by ring
  refine ⟨n ^ 4, n ^ 2, t, by positivity, room, t_pos.le, ?_⟩
  have root_r : √((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [show ((n ^ 4 : ℕ) : ℝ) = ((n : ℝ) ^ 2) ^ 2 by push_cast; ring, sqrt_sq (by positivity)]
  have root_m : √((n ^ 2 : ℕ) : ℝ) = n := by rw [Nat.cast_pow, sqrt_sq n_pos.le]
  have decay : exp (-2 * (n ^ 2 : ℕ) * t ^ 2) = q ^ n ^ 2 := by
    rw [← exp_nat_mul]
    ring_nf
  have share : 2 * ((n ^ 2 : ℕ) : ℝ) / 2 ^ n ^ 4 ≤ 2 * (n : ℝ)⁻¹ ^ 2 := by
    have : (n : ℝ) ^ 4 ≤ 2 ^ n ^ 4 := by exact_mod_cast wide
    calc _ ≤ 2 * ((n ^ 2 : ℕ) : ℝ) / (n : ℝ) ^ 4 := by gcongr
      _ = _ := by push_cast; field_simp
  have share_le : 0 ≤ 1 - 2 * (n : ℝ)⁻¹ ^ 2 := by
    have : (n : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ n_pos (by norm_num)]
      norm_num
      exact_mod_cast two_le
    nlinarith [inv_pos.2 n_pos]
  -- the root of a bound that has been divided by `n ^ 4`
  have root (z : ℝ) : √(z / (n : ℝ) ^ 4) = √z / (n : ℝ) ^ 2 := by
    rw [sqrt_div' _ (by positivity), show (n : ℝ) ^ 4 = ((n : ℝ) ^ 2) ^ 2 by ring,
      sqrt_sq (by positivity)]
  rw [root_r, root_m, decay]
  calc _ ≤ c * (√((2 / π + 4 * t) / (n ^ 4 : ℕ) + 8 * q ^ n ^ 2) + √(1 / 2 ^ n ^ 4)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [hc]; exact le_max_left _ _) (sq_nonneg _)
    _ = c * (√(2 / π + 4 * t + 8 * (((n ^ 2 : ℕ) : ℝ) ^ 2 * q ^ n ^ 2)) +
          √(((n ^ 4 : ℕ) : ℝ) ^ 1 * (1 / 2) ^ n ^ 4)) ^ 2 / (n : ℝ) ^ 4 := by
        have h1 : (2 / π + 4 * t) / (n ^ 4 : ℕ) + 8 * q ^ n ^ 2 =
            (2 / π + 4 * t + 8 * (((n ^ 2 : ℕ) : ℝ) ^ 2 * q ^ n ^ 2)) / (n : ℝ) ^ 4 := by
          push_cast
          field_simp
        have h2 : (1 : ℝ) / 2 ^ n ^ 4 =
            ((n ^ 4 : ℕ) : ℝ) ^ 1 * (1 / 2) ^ n ^ 4 / (n : ℝ) ^ 4 := by
          rw [one_div_pow]
          push_cast
          field_simp
        rw [h1, h2, root, root]
        field_simp
    _ < (1 - 2 * (n : ℝ)⁻¹ ^ 2) ^ 2 / (1 + 2 * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ ^ 2) ^ 2 / (n : ℝ) ^ 4 :=
        div_lt_div_of_pos_right less (by positivity)
    _ = (1 - 2 * (n : ℝ)⁻¹ ^ 2) ^ 2 / (1 + (n : ℝ) ^ 2 + 2 * n) ^ 2 := by
        rw [div_div]
        congr 1
        field_simp
        ring
    _ ≤ (1 - 2 * ((n ^ 2 : ℕ) : ℝ) / 2 ^ n ^ 4) ^ 2 / (1 + (n : ℝ) ^ 2 + 2 * n) ^ 2 := by
        gcongr

/-- **The error of the method for random outcomes.** The outcomes lie between `-1` and `1`. Their
means may be any numbers. -/
theorem outcomeError_halfMethod_le {t : ℝ} (ht : 0 ≤ t) {P : (Fin r → Bool) → Measure ℝ}
    (hP : ∀ u, IsProbabilityMeasure (P u) ∧ ∀ᵐ s ∂P u, |s| ≤ 1) [Nonempty (Fin r)] :
    outcomeError (uniformVec (Fin r × (Fin m → Fin r → Bool)))
        (fun ω (u : seenHalf ω) => (u : Fin r → Bool)) (fun _ => uniformVec (Fin r → Bool))
          (halfMethod t) P ≤
      (√((2 / π + 4 * t) / r + 8 * exp (-2 * m * t ^ 2)) + √(1 / 2 ^ r)) ^ 2 := by
  refine (outcomeError_le_of_samplingError_le isProbVec_uniformVec seenHalf _ (fun _ => 1)
    (measurable_halfMethod t) (fun y hy => samplingError_halfMethod_le ht hy) hP).trans_eq ?_
  congr 3
  rw [expectation_const_of_sum isProbVec_uniformVec.sum_eq_one]
  simp [uniformVec, sq]

/-- **No weighting comes close to this method.** For every `c` below `π / 2` there are sizes, a
distance `t` and a number `E` with two properties. The error of the method is at most `E` for all
random outcomes between `-1` and `1`. And every weighting has some fixed numbers `1` and `-1` at
which its error is larger than `c * E`. -/
theorem exists_outcomeError_halfMethod_lt {c : ℝ} (hc : c < π / 2) :
    ∃ (r m : ℕ) (t E : ℝ), 0 < r ∧
      (∀ P : (Fin r → Bool) → Measure ℝ,
        (∀ u, IsProbabilityMeasure (P u) ∧ ∀ᵐ s ∂P u, |s| ≤ 1) →
          outcomeError (uniformVec (Fin r × (Fin m → Fin r → Bool)))
            (fun ω (u : seenHalf ω) => (u : Fin r → Bool)) (fun _ => uniformVec (Fin r → Bool))
              (halfMethod t) P ≤ E) ∧
      ∀ w : (ω : Fin r × (Fin m → Fin r → Bool)) → seenHalf ω → ℝ, ∃ x : (Fin r → Bool) → ℝ,
        (∀ u, |x u| = 1) ∧ c * E < samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool)))
          seenHalf (fun _ => uniformVec (Fin r → Bool)) (weighting w) x := by
  obtain ⟨r, m, t, r_pos, room, ht, less⟩ := exists_halfMethod_sizes hc
  have : Nonempty (Fin r) := ⟨⟨0, r_pos⟩⟩
  refine ⟨r, m, t, _, r_pos, fun P hP => outcomeError_halfMethod_le ht hP, fun w => ?_⟩
  obtain ⟨x, hx, big⟩ := exists_samplingError_weighting_ge r_pos room w
  exact ⟨x, hx, less.trans_le big⟩

/-- **The factor `π / 2` cannot be lowered**, not even for the plain mean of numbers between `-1`
and `1`. -/
theorem weightingHalfPiIsSharp : WeightingHalfPiIsSharp := by
  intro c hc
  obtain ⟨r, m, t, E, r_pos, few, many⟩ :=
    exists_outcomeError_halfMethod_lt (max_lt hc (by positivity : 0 < π / 2))
  have : Nonempty (Fin r) := ⟨⟨0, r_pos⟩⟩
  refine ⟨Fin r × (Fin m → Fin r → Bool), Fin r → Bool, inferInstance, inferInstance,
    uniformVec _, seenHalf, halfMethod t, isProbVec_uniformVec, fun w => ?_⟩
  obtain ⟨x, hx, less⟩ := many w
  refine ⟨x, fun u => (hx u).le, fun y hy => lt_of_le_of_lt ?_ less⟩
  have small := few (fun u => Measure.dirac (y u)) fun u => ⟨inferInstance, by
    rw [ae_dirac_eq]
    exact hy u⟩
  rw [outcomeError_dirac] at small
  calc _ ≤ max c 0 * samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) y :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (expectation_nonneg isProbVec_uniformVec.nonneg fun _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left small (le_max_right _ _)

/-- **Several random outcomes.** For every `c` below `π / 2` there are sizes and a number `E` that
serve for every number `k` of outcomes per shown unit. The error of some method is at most `E` for
all random outcomes between `-1` and `1`. And every weighting of all these outcomes has some fixed
numbers `1` and `-1` at which its error is larger than `c * E`. -/
theorem exists_outcomeError_lt {c : ℝ} (hc : c < π / 2) :
    ∃ (r m : ℕ) (E : ℝ), 0 < r ∧ ∀ k : ℕ, 0 < k →
      ∃ Q : Method fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) × Fin k,
        (∀ P : (Fin r → Bool) → Measure ℝ,
          (∀ u, IsProbabilityMeasure (P u) ∧ ∀ᵐ s ∂P u, |s| ≤ 1) →
            outcomeError (uniformVec (Fin r × (Fin m → Fin r → Bool))) (fun _ l => l.1)
              (fun _ => uniformVec (Fin r → Bool)) Q P ≤ E) ∧
        ∀ w : (ω : Fin r × (Fin m → Fin r → Bool)) → seenHalf ω × Fin k → ℝ,
          ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
            c * E < outcomeError (uniformVec (Fin r × (Fin m → Fin r → Bool))) (fun _ l => l.1)
              (fun _ => uniformVec (Fin r → Bool)) (weighting w) fun u => Measure.dirac (x u) := by
  obtain ⟨r, m, t, E, r_pos, few, many⟩ := exists_outcomeError_halfMethod_lt hc
  refine ⟨r, m, E, r_pos, fun k hk => ⟨fun ω y => halfMethod t ω fun u => y (u, ⟨0, hk⟩),
    fun P hP => ?_, fun w => ?_⟩⟩
  · exact (outcomeError_comp_of_injective (S := fun ω => ↥(seenHalf ω) × Fin k)
      (S' := fun ω => ↥(seenHalf ω)) (uniformVec (Fin r × (Fin m → Fin r → Bool)))
      (fun _ l => (l.1 : Fin r → Bool)) (fun _ => uniformVec (Fin r → Bool))
      (measurable_halfMethod t) (e := fun _ u => (u, ⟨0, hk⟩)) (fun _ _ _ => congrArg Prod.fst)
      fun u => (hP u).1).trans_le (few P hP)
  · obtain ⟨x, hx, less⟩ := many fun ω u => ∑ l, w ω (u, l)
    refine ⟨x, hx, less.trans_eq ?_⟩
    simp only [samplingError, outcomeError_dirac, weighting, Fintype.sum_prod_type, sum_mul]

/-- **The factor `π / 2` cannot be lowered if only random outcomes are seen.** -/
theorem weightingHalfPiIsSharpOutcomes : WeightingHalfPiIsSharpOutcomes := by
  intro c hc
  obtain ⟨r, m, E, r_pos, hE⟩ := exists_outcomeError_lt (max_lt hc (by positivity : 0 < π / 2))
  have : Nonempty (Fin r) := ⟨⟨0, r_pos⟩⟩
  refine ⟨Fin r × (Fin m → Fin r → Bool), Fin r → Bool, inferInstance, inferInstance,
    uniformVec _, seenHalf, isProbVec_uniformVec, fun k hk => ?_⟩
  obtain ⟨Q, few, many⟩ := hE k hk
  refine ⟨Q, fun w => ?_⟩
  obtain ⟨x, hx, less⟩ := many w
  refine ⟨fun u => Measure.dirac (x u), fun u => ⟨inferInstance, dirac_signs (hx u)⟩, fun P hP =>
    lt_of_le_of_lt ?_ less⟩
  calc _ ≤ max c 0 * outcomeError (uniformVec (Fin r × (Fin m → Fin r → Bool)))
        (fun _ l => l.1) (fun _ => uniformVec (Fin r → Bool)) Q P :=
        mul_le_mul_of_nonneg_right (le_max_left _ _)
          (expectation_nonneg isProbVec_uniformVec.nonneg fun _ =>
            integral_nonneg fun _ => sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (few P hP) (le_max_right _ _)

end Large

end

end WeightedMeans.Statistics.Estimation
