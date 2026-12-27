module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

@[expose] public section

/-! # The size and the sign of a normal variable

* `integral_abs_gaussianReal_zero`: the mean of `|g|` is `√(2 / π)` times the standard deviation,
  for a normal variable `g` with mean zero.
* `sqrt_variance_mul_integral_sign_mul`: let `(g, h)` be jointly normal with means zero. Replace `g`
  by its standard deviation times its sign. This multiplies the covariance with `h` by `√(2 / π)`.
  The factor is the same for every `h`.
-/

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The mean of `|g|` for a normal variable `g` with mean zero and variance `v` is
`√(2 / π) * √v`. -/
theorem integral_abs_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal 0 v = √(2 / π) * √(v : ℝ) := by
  by_cases hv : v = 0
  · simp [hv]
  have pos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have key := integral_comp_abs
    (f := fun x => (√(2 * π * v))⁻¹ * (x ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * x ^ (2 : ℝ))))
  rw [integral_const_mul (√(2 * π * v))⁻¹ fun x : ℝ =>
      x ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * x ^ (2 : ℝ)),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by positivity)] at key
  rw [integral_gaussianReal_eq_integral_smul hv]
  calc ∫ x, gaussianPDFReal 0 v x • |x|
      = ∫ x : ℝ, (√(2 * π * v))⁻¹ *
          (|x| ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * |x| ^ (2 : ℝ))) := by
        congr 1
        funext x
        rw [gaussianPDFReal, sub_zero, smul_eq_mul, rpow_one, rpow_two, sq_abs]
        ring_nf
    _ = √(2 / π) * √(v : ℝ) := by
        rw [key, show -((1 : ℝ) + 1) / 2 = -1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
          Gamma_one, rpow_neg_one, inv_inv, ← sqrt_mul (by positivity)]
        have split : √(2 * π * v) * √(2 / π * v) = 2 * v := by
          rw [← sqrt_mul (by positivity), show 2 * π * v * (2 / π * v) = (2 * v : ℝ) ^ 2 by
            field_simp, sqrt_sq (by positivity)]
        have ne : √(2 * π * v) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
        rw [← mul_right_inj' ne, split]
        field_simp

/-- **A normal variable and its sign.** Let `(g, h)` be jointly normal with means zero. The
standard deviation of `g` times the mean of `sign g * h` is `√(2 / π)` times the covariance of `g`
and `h`. The sign of zero counts as `1`. -/
theorem sqrt_variance_mul_integral_sign_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g h : Ω → ℝ} (law : HasGaussianLaw (fun ω => (g ω, h ω)) P) (hg : ∫ ω, g ω ∂P = 0)
    (hh : ∫ ω, h ω ∂P = 0) :
    √(Var[g; P]) * ∫ ω, (if 0 ≤ g ω then 1 else -1) * h ω ∂P = √(2 / π) * cov[g, h; P] := by
  have := law.isProbabilityMeasure
  have Lg := law.fst
  have Lh := law.snd
  by_cases zero : Var[g; P] = 0
  · have const := ae_eq_integral_of_variance_eq_zero Lg.memLp_two zero
    have null : cov[g, h; P] = 0 := by
      rw [covariance]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [const] with ω hω
      simp [hω]
    simp [zero, null]
  have pos : 0 < Var[g; P] := (variance_nonneg _ _).lt_of_ne' zero
  let c := cov[g, h; P] / Var[g; P]
  let s : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  have hs : Measurable s := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have law' : HasGaussianLaw (fun ω => (g ω, h ω - c * g ω)) P :=
    law.map ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ))
  have ind : IndepFun g (fun ω => h ω - c * g ω) P := by
    refine law'.indepFun_of_covariance_eq_zero ?_
    rw [covariance_fun_sub_right Lg.memLp_two Lh.memLp_two (Lg.memLp_two.const_mul c),
      covariance_const_mul_right, covariance_self Lg.aemeasurable]
    simp only [c]
    field_simp
    ring
  have rest : ∫ ω, s (g ω) * (h ω - c * g ω) ∂P = 0 := by
    have := IndepFun.integral_fun_mul_eq_mul_integral (ind.comp hs measurable_id)
      (hs.comp_aemeasurable Lg.aemeasurable).aestronglyMeasurable
      law'.snd.aemeasurable.aestronglyMeasurable
    simp only [Function.comp_def, id] at this
    rw [this, integral_sub Lh.integrable (Lg.integrable.const_mul c), integral_const_mul, hg, hh]
    simp
  have size : ∫ ω, s (g ω) * g ω ∂P = √(2 / π) * √(Var[g; P]) := by
    have abs_eq (t : ℝ) : s t * t = |t| := by
      by_cases ht : 0 ≤ t
      · simp [s, ht, abs_of_nonneg ht]
      · simp [s, ht, abs_of_neg (not_le.1 ht)]
    simp_rw [abs_eq]
    rw [← integral_map (f := fun t : ℝ => |t|) Lg.aemeasurable (by fun_prop),
      Lg.map_eq_gaussianReal, hg, integral_abs_gaussianReal_zero, coe_toNNReal _ pos.le]
  have bound (t : ℝ) : ‖s t‖ ≤ 1 := by
    by_cases ht : 0 ≤ t <;> simp [s, ht]
  have int₁ : Integrable (fun ω => s (g ω) * (h ω - c * g ω)) P :=
    law'.snd.integrable.bdd_mul (hs.comp_aemeasurable Lg.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω => bound _)
  have int₂ : Integrable (fun ω => s (g ω) * g ω) P :=
    Lg.integrable.bdd_mul (hs.comp_aemeasurable Lg.aemeasurable).aestronglyMeasurable
      (.of_forall fun ω => bound _)
  have total : ∫ ω, s (g ω) * h ω ∂P = c * (√(2 / π) * √(Var[g; P])) := by
    rw [← size, ← integral_const_mul, ← add_zero (∫ ω, c * (s (g ω) * g ω) ∂P), ← rest,
      ← integral_add (int₂.const_mul c) int₁]
    congr 1
    funext ω
    ring
  change √(Var[g; P]) * ∫ ω, s (g ω) * h ω ∂P = _
  rw [total]
  calc √(Var[g; P]) * (c * (√(2 / π) * √(Var[g; P])))
      = √(2 / π) * (c * (√(Var[g; P]) * √(Var[g; P]))) := by ring
    _ = √(2 / π) * cov[g, h; P] := by
        rw [mul_self_sqrt pos.le]
        simp only [c]
        field_simp

end WeightedMeans.Foundations.Probability
