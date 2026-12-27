module

public import WeightedMeans.Statistics.Estimation.WeightingClippedStatement
public import WeightedMeans.Foundations.Probability.DrawnBy
public import WeightedMeans.Foundations.Probability.Hoeffding
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # Variance and a squared excess bound for empirical averages

The exponential tilt uses the Hoeffding lemma (Hoeffding 1963) through
Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`. Taking
the positive part before applying the exponential retains a factor
of exp(-2) for the squared excess.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {α : Type*} [Fintype α] {w g : α → ℝ} {m : ℕ}

private theorem halfSampleNoise_sum (hm : 0 < m) (w g : α → ℝ) (z : Fin m → α) :
    halfSampleNoise w g z = (∑ j, centered w g (z j)) * (2 * (m : ℝ))⁻¹ := by
  have hp : (m : ℝ) ≠ 0 := by positivity
  simp only [halfSampleNoise, centered, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The exact mean and second moment include variation between distinct
iid draws, even if they select a common unit. -/
theorem halfSampleNoise_moments (hw : IsProbVec w) (hm : 0 < m) (g : α → ℝ) :
    expectation (tensor fun _ : Fin m => w) (halfSampleNoise w g) = 0 ∧
    expectation (tensor fun _ : Fin m => w)
      (fun z => halfSampleNoise w g z ^ 2) = variance w g / (4 * m) := by
  have he : halfSampleNoise w g (m := m) =
      fun z => (∑ j, centered w g (z j)) * (2 * (m : ℝ))⁻¹ :=
    funext (halfSampleNoise_sum hm w g)
  have hzero := expectation_centered hw.sum_eq_one g
  have hcoord (i : Fin m) := expectation_eval_tensor
    («π» := fun _ : Fin m => w) (fun _ => hw.sum_eq_one) i (centered w g)
  have hsq := expectation_sq_sum_tensor («π» := fun _ : Fin m => w) (g := fun _ => centered w g)
    (fun _ => hw.sum_eq_one) (fun _ => hzero)
  constructor
  · rw [he, expectation_mul_const, expectation_sum]
    simp [hcoord, hzero]
  · simp only [he, mul_pow, expectation_mul_const, hsq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, variance]
    have hp : (m : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem halfSampleNoise_variance_le (hw : IsProbVec w) (hm : 0 < m) (hg : ∀ u, |g u| ≤ 1) :
    expectation (tensor fun _ : Fin m => w)
      (fun z => halfSampleNoise w g z ^ 2) ≤ 1 / (4 * m) := by
  rw [(halfSampleNoise_moments hw hm g).2, variance_eq_sub hw.sum_eq_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sub_le_self _ (sq_nonneg _)).trans ?_
  rw [← expectation_const_of_sum hw.sum_eq_one 1]
  refine expectation_mono hw.nonneg fun u => ?_
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hg u) 2

open MeasureTheory ProbabilityTheory

/-- Hoeffding exponential moment for an average of independent scores
in a common interval of width one, centered at the population mean. -/
theorem integral_exp_halfSampleNoise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P)
    (hb : ∀ᵐ u ∂P, |f u| ≤ 1) (hm : 0 < m) (a : ℝ) :
    Integrable (fun z : Fin m → Ω => exp (a * (((∑ j, f (z j)) / m - (∫ u, f u ∂P)) / 2)))
      (Measure.pi (fun _ => P)) ∧
    ∫ z : Fin m → Ω, exp (a * (((∑ j, f (z j)) / m - (∫ u, f u ∂P)) / 2))
        ∂Measure.pi (fun _ => P) ≤ exp (a ^ 2 / (8 * m)) := by
  have hpos : (m : ℝ) ≠ 0 := by positivity
  let s := a / (2 * m)
  let b := ∫ u, f u ∂P
  have hi : ∀ᵐ u ∂P, f u ∈ Set.Icc (-1) 1 := hb.mono fun _ h => abs_le.mp h
  have hmgf : (∫ u, exp (s * (f u - b)) ∂P) ≤ exp (s ^ 2 / 2) := by
    have h := (hasSubgaussianMGF_of_mem_Icc hf hi).mgf_le s
    simp only [mgf, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat] at h
    norm_num at h
    exact h
  have hfactor (z : Fin m → Ω) :
      exp (a * (((∑ j, f (z j)) / m - b) / 2)) =
        ∏ j, exp (s * (f (z j) - b)) := by
    rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib]
    simp only [s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    field_simp
  dsimp only [b] at hfactor
  simp_rw [hfactor]
  constructor
  · exact Integrable.fintype_prod (f := fun _ u => exp (s * (f u - b)))
      (fun _ => (hasSubgaussianMGF_of_mem_Icc hf hi).integrable_exp_mul s)
  rw [integral_fintype_prod_eq_pow (fun u => exp (s * (f u - b))), Fintype.card_fin]
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) hmgf m).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  dsimp [s]
  field_simp
  ring

theorem halfSampleNoise_mgf (hw : IsProbVec w) (hm : 0 < m)
    (hg : ∀ u, |g u| ≤ 1) (a : ℝ) :
    expectation (tensor fun _ : Fin m => w)
      (fun z => exp (a * halfSampleNoise w g z)) ≤ exp (a ^ 2 / (8 * m)) := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have h := integral_exp_halfSampleNoise (P := toMeasure w hw)
    (measurable_of_finite g).aemeasurable (ae_of_all _ hg) hm a
  rw [expectation_eq_integral (isProbVec_tensor fun _ => hw), toMeasure_tensor]
  simp_rw [halfSampleNoise, expectation_eq_integral hw]
  exact h.2

end WeightedMeans.Statistics.Estimation
