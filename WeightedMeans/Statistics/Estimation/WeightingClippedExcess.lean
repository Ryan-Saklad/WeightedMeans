module

public import WeightedMeans.Statistics.Estimation.WeightingClippedNoise
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # The cost of fluctuations beyond a scalar threshold -/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability MeasureTheory

/-- The smallest shifted exponential majorant at a fixed positive tilt
touches the squared positive part at q = 2/a. -/
theorem positive_sq_le_exp {a : ℝ} (ha : 0 < a) (q : ℝ) :
    max q 0 ^ 2 ≤ 4 / a ^ 2 * exp (a * q - 2) := by
  rcases le_total q 0 with hq | hq
  · rw [max_eq_right hq, zero_pow (by decide : 2 ≠ 0)]
    positivity
  have h : q ≤ 2 / a * exp (a * q / 2 - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [Real.add_one_le_exp (a * q / 2 - 1)]
  rw [max_eq_left hq]
  refine (pow_le_pow_left₀ hq h 2).trans_eq ?_
  rw [mul_pow, div_pow, ← Real.exp_nat_mul]
  push_cast
  rw [show (2 : ℝ) * (a * q / 2 - 1) = a * q - 2 by ring]
  ring

private theorem excess_point {a : ℝ} (ha : 0 < a) (z t : ℝ) :
    max (|z| - t) 0 ^ 2 ≤
      (4 / a ^ 2 * exp (-2 - a * t)) * (exp (a * z) + exp (-a * z)) := by
  refine (positive_sq_le_exp ha _).trans ?_
  rw [show a * (|z| - t) - 2 = -2 - a * t + a * |z| by ring, exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    exact le_add_of_nonneg_right (exp_pos _).le
  · rw [abs_of_nonpos hz, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The argument needs an exponential moment bound at just the two tilts a and -a. -/
theorem integral_excess_le {z : Ω → ℝ} {a V : ℝ} (ha : 0 < a)
    (h₁ : Integrable (fun u => exp (a * z u)) P)
    (h₂ : Integrable (fun u => exp (-a * z u)) P)
    (hu : (∫ u, exp (a * z u) ∂P) ≤ exp V)
    (hl : (∫ u, exp (-a * z u) ∂P) ≤ exp V)
    (t : ℝ) :
    (∫ u, max (|z u| - t) 0 ^ 2 ∂P) ≤ 8 / a ^ 2 * exp (-2 - a * t + V) := by
  let C := 4 / a ^ 2 * exp (-2 - a * t)
  have hC : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun u => C * (exp (a * z u) + exp (-a * z u))) P :=
    (h₁.add h₂).const_mul C
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    (ae_of_all _ fun u => excess_point ha (z u) t)).trans ?_
  rw [integral_const_mul, integral_add h₁ h₂]
  refine (mul_le_mul_of_nonneg_left (add_le_add hu hl) hC).trans_eq ?_
  rw [exp_add]
  dsimp [C]
  ring

variable {m : ℕ}

/-- Independent real observations may have any law supported on [-1,1].
The noise after division by two is centered in an interval of length one. -/
theorem integral_halfSample_excess [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hb : ∀ᵐ u ∂P, |f u| ≤ 1) (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (∫ z : Fin m → Ω, max (|((∑ j, f (z j)) / m - (∫ u, f u ∂P)) / 2| - t) 0 ^ 2
      ∂Measure.pi (fun _ => P)) ≤ 8 / a ^ 2 * exp (-2 - a * t + a ^ 2 / (8 * m)) := by
  have h₁ := integral_exp_halfSampleNoise hf hb hm a
  have h₂ := integral_exp_halfSampleNoise hf hb hm (-a)
  refine integral_excess_le ha h₁.1 h₂.1 h₁.2 ?_ t
  simpa only [neg_sq] using h₂.2

/-- Exponential bound at every positive tilt. -/
theorem halfSampleExcess_exp (hm : 0 < m) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HalfSampleExcess m t (8 / a ^ 2 * exp (-2 - a * t + a ^ 2 / (8 * m))) := by
  intro α _ w hw g hg
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  rw [expectation_eq_integral (isProbVec_tensor fun _ => hw), toMeasure_tensor]
  simp_rw [halfSampleNoise, expectation_eq_integral hw]
  exact integral_halfSample_excess (P := toMeasure w hw) (measurable_of_finite g).aemeasurable (ae_of_all _ hg) hm ha t

/-- Taking a = 4 m t gives a closed form with no tilt parameter. -/
theorem halfSampleExcess_hoeffding (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    HalfSampleExcess m t (exp (-2 * m * t ^ 2 - 2) / (2 * m ^ 2 * t ^ 2)) := by
  have he : -2 - 4 * (m : ℝ) * t * t + (4 * (m : ℝ) * t) ^ 2 / (8 * m) =
      -2 * m * t ^ 2 - 2 := by
    have hp : (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have heq : exp (-2 * m * t ^ 2 - 2) / (2 * m ^ 2 * t ^ 2) =
      8 / (4 * (m : ℝ) * t) ^ 2 * exp (-2 - 4 * (m : ℝ) * t * t +
        (4 * (m : ℝ) * t) ^ 2 / (8 * m)) := by
    rw [he]
    ring
  rw [heq]
  intro α _ w hw g hg
  exact halfSampleExcess_exp hm (a := 4 * m * t) (by positivity) t hw hg

end WeightedMeans.Statistics.Estimation
