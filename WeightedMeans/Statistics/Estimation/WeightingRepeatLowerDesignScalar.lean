module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSExact
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerDesignStatement
import Mathlib.Tactic

@[expose] public section

/-! # A supporting line in the number of observed sites

For each possible number of sites, choose the coefficient that cancels the mixed
term of a common signed-mean comparison. The resulting lower bound is convex in
that number. Its line at the budget suffices, even when the count is zero.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

private theorem collapse {u r v a b : ℝ} (mix : b * (u - v) = a * (1 - r * u)) :
    b * (r * (u - v) ^ 2 + (1 - r * v) * v) + a * (1 - r * u) ^ 2 =
      b * (1 - r * v) * u := by
  linear_combination -(1 - r * u) * mix

/-- The supporting-line slope is nonpositive, so an upper bound on the expected size
is sufficient. The case `U = v` corresponds to omitting just one site on average. -/
theorem support_line {U m v a b : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 < b)
    (hA : U - v = a) (hB : 1 - m * U = b)
    (bal : m * (U - v) ^ 2 + (1 - m * v) * v = b ^ 2) {r : ℝ} (hr : 0 ≤ r) :
    ∃ u w : ℝ, u - v = a * w ∧ 1 - r * u = b * w ∧
      (a + b) * b ^ 2 + b * U ^ 2 * (m - r) ≤
        b * (r * (u - v) ^ 2 + (1 - r * v) * v) + a * (1 - r * u) ^ 2 := by
  let D := b + a * r
  have hd : 0 < D := by unfold D; positivity
  let u := (a + b * v) / D
  let w := (1 - r * v) / D
  have ua : u - v = a * w := by
    unfold u w
    field_simp
    unfold D
    ring
  have ub : 1 - r * u = b * w := by
    unfold u w
    field_simp
    unfold D
    ring
  refine ⟨u, w, ua, ub, ?_⟩
  have mix : b * (u - v) = a * (1 - r * u) := by rw [ua, ub]; ring
  have ref : b * (U - v) = a * (1 - m * U) := by rw [hA, hB, mul_comm]
  have at_m := collapse ref
  rw [bal, hB] at at_m
  have diff : (1 - r * v) * u - (1 - m * v) * U = (m - r) * U * u := by
    have h : (1 - m * U) * (u - v) = (U - v) * (1 - r * u) := by
      rw [hA, hB, mix]
    linear_combination h
  have slope : D * (u - U) = (m - r) * a * U := by
    rw [mul_sub, show D * u = a + b * v from mul_div_cancel₀ _ hd.ne']
    unfold D
    rw [← hA, ← hB]
    ring
  have pos : 0 ≤ (m - r) * (u - U) := by
    apply nonneg_of_mul_nonneg_left _ hd
    rw [mul_comm _ D, mul_left_comm, slope]
    have sq : 0 ≤ (m - r) ^ 2 * a * U := by positivity
    linarith only [sq]
  rw [collapse mix]
  linarith only [at_m, congrArg (b * ·) diff, mul_nonneg (mul_nonneg hb.le hU) pos]

/-- A sample coefficient that gives equal risk at a unanimous and a dispersed population
also satisfies the common-prior matching condition. -/
theorem balanced_slope {N m : ℕ} (hN : 1 < N) (hm0 : 0 < m) (hm : m < N)
    {v : ℝ} (hv : 0 ≤ v) (hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ))) :
    let U := (1 / (1 + v)) / m
    0 < v / (1 + v) ∧ 1 - m * U = v / (1 + v) ∧
      m * (U - 1 / N) ^ 2 + (1 - m * (1 / N)) * (1 / N) = (v / (1 + v)) ^ 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : (m : ℝ) < N := by exact_mod_cast hm
  have hd := sub_pos.mpr hn
  have diff := sub_pos.mpr hl
  have hp : 0 < v := by
    have hs : 0 < v ^ 2 := hv2 ▸ div_pos diff (by positivity)
    nlinarith
  have h := (eq_div_iff (by positivity : (m : ℝ) * (N - 1 : ℝ) ≠ 0)).mp hv2
  dsimp only
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -(N : ℝ) * h

end RepeatLower

end WeightedMeans.Statistics.Estimation
