module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSample
import Mathlib.Tactic

@[expose] public section

/-! # Exact variance of a simple random sample mean

The standard finite-population correction (Cochran 1977, Theorem 2.2) follows by
evaluating the inclusion matrix on centered vectors. We keep the exact formula before
bounding the population variance by one.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {N m : ℕ}

/-- Sum of sampled values, written using inclusion indicators. -/
def subtotal (hm : m ≤ N) (y : Fin N → ℝ) (ω : Equiv.Perm (Fin N)) :=
  ∑ i, seen hm i ω * y i

theorem seen_subtotal (hN : 1 < N) (hm : m ≤ N) {y : Fin N → ℝ} (hy : ∑ i, y i = 0)
    (i : Fin N) :
    expectation (uniformVec _) (fun ω => seen hm i ω * subtotal hm y ω) =
      ((m : ℝ) / N * ((N - m : ℝ) / (N - 1 : ℝ))) * y i := by
  let q := (m : ℝ) / N
  let r := q * (m - 1 : ℝ) / (N - 1 : ℝ)
  let f (j : Fin N) (ω : Equiv.Perm (Fin N)) := seen hm i ω * seen hm j ω * y j
  have ef (j) : expectation (uniformVec _) (f j) =
      r * y j + if j = i then (q - r) * y i else 0 := by
    unfold f
    rw [expectation_mul_const]
    by_cases h : j = i
    · simp only [h, ↓reduceIte, seen_mul_self, seen_mean]
      unfold q
      ring
    rw [ite_eq_right h, add_zero, seen_pair hN hm (Ne.symm h)]
  have sf (ω) : ∑ j, f j ω = seen hm i ω * subtotal hm y ω := by
    simp only [f, subtotal, mul_sum, mul_assoc]
  have all := expectation_sum univ (uniformVec _) f
  simp only [sf, ef, sum_add_distrib, ← mul_sum, hy, mul_zero, zero_add,
    sum_ite_eq', mem_univ, ↓reduceIte] at all
  rw [all]
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have h : (N - 1 : ℝ) ≠ 0 := (sub_pos.mpr hN').ne'
  unfold r q
  field_simp
  ring

theorem subtotal_second (hN : 1 < N) (hm : m ≤ N) {y : Fin N → ℝ} (hy : ∑ i, y i = 0) :
    expectation (uniformVec _) (fun ω => subtotal hm y ω ^ 2) =
      ((m : ℝ) / N * ((N - m : ℝ) / (N - 1 : ℝ))) * ∑ i, y i ^ 2 := by
  let f (i : Fin N) (ω : Equiv.Perm (Fin N)) := seen hm i ω * subtotal hm y ω * y i
  have sf (ω) : ∑ i, f i ω = subtotal hm y ω ^ 2 := by
    simp only [f, mul_right_comm _ (subtotal hm y ω), ← sum_mul, sq]
    rfl
  have all := expectation_sum univ (uniformVec _) f
  simp only [sf] at all
  rw [all, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold f
  rw [expectation_mul_const, seen_subtotal hN hm hy, sq, mul_assoc]

theorem sample_difference (hm : m ≤ N) (hm0 : 0 < m) (x : Fin N → ℝ) (a : ℝ)
    (ω : Equiv.Perm (Fin N)) :
    (∑ i : ↥(sample hm ω), 1 / (m : ℝ) * x i) - a =
      1 / (m : ℝ) * subtotal hm (fun i => x i - a) ω := by
  have eq : subtotal hm (fun i => x i - a) ω = (∑ i ∈ sample hm ω, x i) - m * a := by
    unfold subtotal
    simp [seen, ite_mul, sum_sub_distrib]
  rw [sum_coe_sort (sample hm ω) (fun i => 1 / (m : ℝ) * x i), ← mul_sum, eq]
  field_simp

theorem sample_error (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m) (x : Fin N → ℝ) :
    samplingError (uniformVec _) (sample hm) (fun _ => uniformVec (Fin N))
      (weighting fun _ _ => 1 / (m : ℝ)) x =
      (N - m : ℝ) / (m * (N - 1 : ℝ)) *
        ((∑ i, (x i - expectation (uniformVec _) x) ^ 2) / N) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have h : (N - 1 : ℝ) ≠ 0 := (sub_pos.mpr hN').ne'
  have centered : ∑ i, (x i - expectation (uniformVec _) x) = 0 := by
    simp only [expectation, uniformVec_apply, Fintype.card_fin, ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  unfold samplingError weighting
  change expectation (uniformVec _) (fun ω =>
      ((∑ i : ↥(sample hm ω), 1 / (m : ℝ) * x i) - expectation (uniformVec _) x) ^ 2) = _
  simp only [sample_difference hm hm0, mul_pow, expectation_const_mul, subtotal_second hN hm centered]
  field_simp

theorem sample_error_le (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m) {x : Fin N → ℝ}
    (hx : ∀ i, |x i| ≤ 1) :
    samplingError (uniformVec _) (sample hm) (fun _ => uniformVec (Fin N))
      (weighting fun _ _ => 1 / (m : ℝ)) x ≤
      (N - m : ℝ) / (m * (N - 1 : ℝ)) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
  have hn : (0 : ℝ) < N := by linarith
  have h : 0 < (N - 1 : ℝ) := sub_pos.mpr hN'
  rw [sample_error hN hm hm0]
  refine mul_le_of_le_one_right (div_nonneg (sub_nonneg.mpr hm') (by positivity))
    ((div_le_iff₀ hn).mpr ?_)
  have bound : ∑ i, x i ^ 2 ≤ (N : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin N, (1 : ℝ) := sum_le_sum fun i _ =>
        by nlinarith [(abs_le.mp (hx i)).1, (abs_le.mp (hx i)).2]
      _ = _ := by simp
  let a := expectation (uniformVec _) x
  have eq : ∑ i, x i = N * a := by
    simp only [a, expectation, uniformVec_apply, Fintype.card_fin, ← mul_sum]
    field_simp
  have expand (i : Fin N) : (x i - a) ^ 2 = x i ^ 2 - 2 * a * x i + a ^ 2 := by ring
  change ∑ i, (x i - a) ^ 2 ≤ _
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, eq, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [bound, mul_nonneg hn.le (sq_nonneg a)]

end RepeatLower

end WeightedMeans.Statistics.Estimation
