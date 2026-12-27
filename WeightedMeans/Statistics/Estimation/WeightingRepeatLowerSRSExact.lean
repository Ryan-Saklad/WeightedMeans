module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSMixed
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSMoments
import Mathlib.Tactic

@[expose] public section

/-! # Exact-data minimax risk for sampling without replacement

The shrunken mean equalizes risk on all sign populations. Its coefficient on each
sampled sign lies between the population and sample coefficients, including the
one-omission boundary. This is the sign condition needed by the score comparison.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

variable {N m : ℕ} {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {A : Ω → Finset (Fin N)}

theorem shrinkage_bounds (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m)
    {v : ℝ} (hv : 0 ≤ v) (hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ))) :
    1 / (N : ℝ) ≤ (1 / (1 + v)) / m ∧
    m * ((1 / (1 + v)) / m) ≤ N * (1 / (N : ℝ)) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := by linarith
  have hm' : (0 : ℝ) < m := by positivity
  have h1 : (0 : ℝ) < N - 1 := sub_pos.mpr hN'
  have bound : m * v ≤ N - (m : ℝ) := by
    rcases hm.eq_or_lt with eq | less
    · subst m
      simp only [sub_self, zero_div] at hv2
      have : v = 0 := by nlinarith
      simp [this]
    have diff : (m : ℝ) + 1 ≤ N := by exact_mod_cast less
    have d : (0 : ℝ) < N - m := by linarith
    have bound : (m : ℝ) ≤ (N - 1 : ℝ) * (N - m : ℝ) :=
      (show (m : ℝ) ≤ N - 1 by linarith).trans
        (le_mul_of_one_le_right h1.le (by linarith))
    have sq : ((m : ℝ) * v) ^ 2 ≤ (N - m : ℝ) ^ 2 := by
      rw [mul_pow, hv2, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg hm'.le d.le)]
    nlinarith only [d, sq]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [bound]
  · rw [mul_div_cancel₀ _ hm'.ne', mul_div_cancel₀ _ hn.ne']
    exact (div_le_one (by positivity)).mpr (by linarith)

theorem exact_upper (hN : 1 < N) (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m)
    {v : ℝ} (hv : 0 ≤ v) (hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ)))
    {x : Fin N → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    samplingError p A (fun _ => uniformVec (Fin N))
      (weighting fun _ _ => (1 / (1 + v)) / m) x ≤ (v / (1 + v)) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  rw [equalizer hp mom hv hv2]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  have prob : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  calc
    _ ≤ expectation (uniformVec _) (fun _ : Fin N => 1) := expectation_mono prob.nonneg
      fun i => by nlinarith [(abs_le.mp (hx i)).1, (abs_le.mp (hx i)).2]
    _ = _ := expectation_const_of_sum prob.sum_eq_one 1

theorem exact_lower (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m)
    (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m)
    {v : ℝ} (hv : 0 ≤ v) (hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ)))
    (Q : Method fun ω => ↥(A ω)) :
    ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
      (v / (1 + v)) ^ 2 ≤ samplingError p A (fun _ => uniformVec (Fin N)) Q x := by
  have : NeZero N := ⟨by omega⟩
  let u := (1 / (1 + v)) / (m : ℝ)
  let record (z : Fin N → Bool) (ω : Ω) (i : ↥(A ω)) := (boolSign (z i) : ℝ)
  let baseline : Method fun ω => ↥(A ω) := weighting fun _ _ => u
  let f (ω) (z : Fin N → Bool) := Q ω (record z ω) - baseline ω (record z ω)
  have inv (ω i) (hi : i ∉ A ω) (z) : f ω (toggle i z) = f ω z := by
    have eq : record (toggle i z) ω = record z ω := by
      funext j
      have h : j.val ≠ i := fun h => hi (h ▸ j.property)
      simp [record, toggle, h]
    simp only [f, eq]
  obtain ⟨lo, high⟩ := shrinkage_bounds hN hm hm0 hv hv2
  obtain ⟨z, cross⟩ := comparison_sign p mom.1 f inv lo high
  let x (i : Fin N) := (boolSign (z i) : ℝ)
  have sign (i) : |x i| = 1 := by unfold x; cases z i <;> simp
  refine ⟨x, sign, ?_⟩
  have target : ∑ i, uniformVec (Fin N) i * x i = 1 / (N : ℝ) * total z := by
    simp only [uniformVec_apply, Fintype.card_fin, ← mul_sum]
    rfl
  have base (ω) : baseline ω (record z ω) = u * partialTotal (A ω) z := by
    unfold baseline weighting record
    rw [sum_coe_sort (A ω) (fun i => u * (boolSign (z i) : ℝ)), ← mul_sum]
    rfl
  have unit (i) : x i ^ 2 = 1 := by rw [← sq_abs, sign, one_pow]
  have ref := equalizer hp mom hv hv2 x
  simp only [unit, expectation_const_of_sum isProbVec_uniformVec.sum_eq_one, mul_one] at ref
  rw [← ref]
  refine (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) cross)).trans ?_
  rw [samplingError, samplingError, ← expectation_const_mul, ← expectation_add]
  refine expectation_mono hp.nonneg fun ω => ?_
  change (baseline ω (record z ω) - ∑ i, uniformVec (Fin N) i * x i) ^ 2 +
    2 * ((u * partialTotal (A ω) z - 1 / N * total z) * f ω z) ≤
    (Q ω (record z ω) - ∑ i, uniformVec (Fin N) i * x i) ^ 2
  rw [target, ← base]
  unfold f
  linarith only [sq_nonneg (Q ω (record z ω) - baseline ω (record z ω))]

end RepeatLower

end WeightedMeans.Statistics.Estimation
