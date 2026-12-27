module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerDesignScore
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRS
import Mathlib.Tactic

@[expose] public section

/-! # Design lower bounds under expected caps on sites and readings

Classical fixed-size minimax results include Hodges and Lehmann (1982) and the
survey by Rinott (2009), Proposition 17. The two budgets here are expectations
over an arbitrary data-independent list design. The estimate may be biased.
The expected-size optimization in Aronow and Lopatto (2026) is for design-unbiased
estimation of a finite-population total.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

private theorem tangent {s M r : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hr : 0 ≤ r) :
    s / ((1 + s) * (M + s)) + s / ((1 + s) * (M + s) ^ 2) * (M - r) ≤
      s / ((1 + s) * (r + s)) := by
  field_simp
  linarith only [sq_nonneg (M - r)]

/-- The auxiliary-size Bernoulli bound needs only an upper bound on the average number
of readings, by a supporting line for the reciprocal. -/
theorem bernoulli_budget {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbVec p)
    {r : Ω → ℝ} (hr : ∀ ω, 0 ≤ r ω) {M s : ℝ} (hs : 0 < s)
    (budget : expectation p r ≤ M) :
    s / ((1 + s) * (M + s)) ≤ expectation p fun ω => s / ((1 + s) * (r ω + s)) := by
  have hM := (expectation_nonneg hp.nonneg hr).trans budget
  have lower := expectation_mono hp.nonneg (fun ω => tangent hs hM (hr ω))
  rw [expectation_add, expectation_const_of_sum hp.sum_eq_one, expectation_const_mul,
    expectation_sub, expectation_const_of_sum hp.sum_eq_one] at lower
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr budget))).trans lower

end RepeatLower

open RepeatLower

theorem weightingRepeatLowerExpectedExact : WeightingRepeatLowerExpectedExact := by
  intro N m Ω _ p A hN hm0 hm hp budget
  dsimp only
  intro Q
  rcases hm.eq_or_lt with eq | lt
  · subst m
    refine ⟨fun _ => 1, by simp, ?_⟩
    rw [sub_self, zero_div, Real.sqrt_zero, zero_div, zero_pow (by decide : 2 ≠ 0)]
    exact expectation_nonneg hp.nonneg fun _ => sq_nonneg _
  let v := Real.sqrt ((N - m : ℝ) / (m * (N - 1 : ℝ)))
  let U := (1 / (1 + v)) / m
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ)) := Real.sq_sqrt (alpha_nonneg hN lt.le)
  have low := (shrinkage_bounds hN lt.le hm0 hv hv2).1
  obtain ⟨pos, matchB, bal⟩ := balanced_slope hN hm0 lt hv hv2
  let f (ω) (z : Fin N → Bool) := Q ω (fun i => boolSign (z i))
  have inv (ω i) (hi : i ∉ A ω) (z) : f ω (toggle i z) = f ω z := by
    unfold f
    refine congrArg (Q ω) (funext fun j => ?_)
    have h : j.val ≠ i := fun e => hi (e ▸ j.property)
    simp [toggle, h]
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  have norm : N * (1 / (N : ℝ)) = 1 := mul_div_cancel₀ _ hN'.ne'
  obtain ⟨z, hard⟩ := random_size_floor (U := U) (by unfold U; positivity)
    (sub_nonneg.mpr low) pos rfl matchB bal norm hp A budget f inv
  refine ⟨fun i => boolSign (z i), fun i => by cases h : z i <;> simp [h], ?_⟩
  simp only [samplingError, uniformVec_apply, Fintype.card_fin, ← mul_sum]
  exact hard

theorem weightingRepeatLowerExpectedReadings : WeightingRepeatLowerExpectedReadings := by
  intro N m k Ω S _ _ p J hN hm0 hm hk hp distinct slots
  have : NeZero N := ⟨by omega⟩
  let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
  let β := 1 / ((m : ℝ) * k)
  dsimp only
  intro Q
  rcases le_total β α with left | right
  · let A (ω) : Finset (Fin N) := univ.image (J ω)
    let D : Method fun ω => ↥(A ω) :=
      fun ω y => Q ω (fun l => y ⟨J ω l, mem_image_of_mem _ (mem_univ _)⟩)
    obtain ⟨x, sign, lower⟩ := weightingRepeatLowerExpectedExact p A hN hm0 hm hp distinct D
    refine ⟨fun i => Measure.dirac (x i), fun i => ⟨inferInstance, dirac_signs (sign i)⟩, ?_⟩
    rw [max_eq_left left, outcomeError_dirac]
    exact lower
  · let s := Real.sqrt (↑(m * k) : ℝ)
    have hs : 0 < s := by unfold s; positivity
    obtain ⟨P, prob, support, lower⟩ := weightingRepeatLowerBayes p J
      (fun _ => uniformVec (Fin N)) hp (fun _ => isProbVec_uniformVec.sum_eq_one) s hs Q
    refine ⟨fun _ => P, fun _ => ⟨prob, support⟩, ?_⟩
    rw [max_eq_right right]
    unfold β
    rw [← Nat.cast_mul, signed_value _ (Nat.mul_pos hm0 hk)]
    refine le_trans (le_of_eq ?_) ((bernoulli_budget hp
      (fun ω => Nat.cast_nonneg (Fintype.card (S ω))) hs slots).trans lower)
    change 1 / (1 + s) ^ 2 = s / ((1 + s) * ((m : ℝ) * k + s))
    have sq : (m : ℝ) * k = s ^ 2 := by
      unfold s
      rw [Real.sq_sqrt (by positivity), Nat.cast_mul]
    rw [sq]
    field_simp
    ring

end WeightedMeans.Statistics.Estimation
