module

public import WeightedMeans.Statistics.Estimation.WeightingComplexFourierStatement
public import WeightedMeans.Foundations.Probability.SignSums
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic

@[expose] public section

/-! # A comparison inequality for sums of fourth roots of unity

The planar projection argument uses two independent signs for every fourth root.
Each real projection has half the complex variance and coefficients bounded by the
largest complex coefficient. The finite sign estimate in `SignSums` applies directly.
Integration over half a circle recovers the complex norm.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Finset Real MeasureTheory
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {r : ℕ}

private def paired (d : Fin r → ℂ) (p : Fin r × Bool) : ℝ :=
  if p.2 then ((d p.1).im - (d p.1).re) / 2 else ((d p.1).im + (d p.1).re) / 2

private theorem paired_bound (d : Fin r → ℂ) {η : ℝ} (hd : ∀ j, ‖d j‖ ≤ η)
    (p : Fin r × Bool) : |paired d p| ≤ η := by
  have hr := abs_le.1 ((Complex.abs_re_le_norm (d p.1)).trans (hd _))
  have hi := abs_le.1 ((Complex.abs_im_le_norm (d p.1)).trans (hd _))
  rw [abs_le, paired]
  split <;> constructor <;> linarith

private theorem paired_sq (d : Fin r → ℂ) :
    (∑ p, paired d p ^ 2) = (∑ j, ‖d j‖ ^ 2) / 2 := by
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun j _ => ?_
  simp [paired, Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem paired_projection (d : Fin r → ℂ) (u : Cube r) :
    (∑ j, d j * letter u j).im = ∑ p, paired d p * boolSign (u p) := by
  rw [Complex.im_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp [paired, Complex.mul_im, letter]
  ring

private theorem expected_projection (d : Fin r → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hd : ∀ j, ‖d j‖ ≤ η) :
    expectation (uniformVec (Cube r)) (fun u => |(∑ j, d j * letter u j).im|) ≤
      √(∑ j, ‖d j‖ ^ 2) / √π + η := by
  simp only [paired_projection]
  have h := expectation_uniformVec_abs_sign_sum_le (paired d) hη (paired_bound d hd)
  rw [paired_sq, ← sqrt_mul (by positivity),
    show 2 / π * ((∑ j, ‖d j‖ ^ 2) / 2) = (∑ j, ‖d j‖ ^ 2) / π by ring,
    sqrt_div (sum_nonneg fun _ _ => sq_nonneg _)] at h
  exact h

/-- The absolute projection of a planar vector integrates to twice its length
over an interval of directions of length `π`. -/
theorem integral_abs_projection (z : ℂ) :
    (∫ θ in (0 : ℝ)..π, |(Complex.exp (θ * Complex.I) * z).im|) = 2 * ‖z‖ := by
  have hsin : (∫ θ in (0 : ℝ)..π, |sin θ|) = 2 := by
    calc
      _ = ∫ θ in (0 : ℝ)..π, sin θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le pi_pos.le] at hθ
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
      _ = 2 := by rw [integral_sin]; norm_num
  have hperiod : Function.Periodic (fun θ => |sin θ|) π := by
    intro θ
    simp [sin_add_pi]
  have hproj (θ : ℝ) : |(Complex.exp (θ * Complex.I) * z).im| =
      ‖z‖ * |sin (z.arg + θ)| := by
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    conv_rhs =>
      rw [← abs_of_nonneg (norm_nonneg z), ← abs_mul]
    congr 1
    rw [sin_add, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
      Complex.norm_mul_cos_arg]
    ring
  simp only [hproj]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_left (fun θ => |sin θ|), add_zero,
    hperiod.intervalIntegral_add_eq z.arg 0, zero_add, hsin, mul_comm]

/-- The mean absolute projection of a finite complex random variable. -/
def projected {A : Type*} [Fintype A] (p : A → ℝ) (Z : A → ℂ) (θ : ℝ) : ℝ :=
  expectation p fun u => |(Complex.exp (θ * Complex.I) * Z u).im|

theorem continuous_projected {A : Type*} [Fintype A] (p : A → ℝ) (Z : A → ℂ) :
    Continuous (projected p Z) := by
  unfold projected expectation
  exact continuous_finsetSum _ fun u _ => by fun_prop

theorem integrated_projection {A : Type*} [Fintype A] (p : A → ℝ) (Z : A → ℂ) :
    (∫ θ in (0 : ℝ)..π, projected p Z θ) = 2 * expectation p (fun u => ‖Z u‖) := by
  have hterm (u : A) :
      Continuous (fun θ : ℝ => p u * |(Complex.exp (θ * Complex.I) * Z u).im|) := by fun_prop
  unfold projected expectation
  rw [intervalIntegral.integral_finsetSum (fun u _ => (hterm u).intervalIntegrable _ _), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_abs_projection]
  ring

/-- A fourth-root sum with coefficient magnitudes bounded by `η` has expected
norm at most the Gaussian value plus `π η / 2`. -/
theorem expected_norm_fourthRoots_le (c : Fin r → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ j, ‖c j‖ ≤ η) :
    expectation (uniformVec (Cube r)) (fun u => ‖∑ j, c j * letter u j‖) ≤
      √π / 2 * √(∑ j, ‖c j‖ ^ 2) + π / 2 * η := by
  let Z := fun u : Cube r => ∑ j, c j * letter u j
  let φ := fun θ : ℝ => Complex.exp (θ * Complex.I)
  let F := fun θ : ℝ => expectation (uniformVec (Cube r)) fun u => |(φ θ * Z u).im|
  let T := ∑ j, ‖c j‖ ^ 2
  have hφ (θ) : ‖φ θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hbound (θ) : F θ ≤ √T / √π + η := by
    have h := expected_projection (fun j => φ θ * c j) hη (fun j => by
      rw [norm_mul, hφ, one_mul]
      exact hc j)
    simp only [norm_mul, hφ, one_mul, mul_assoc, ← mul_sum] at h
    exact h
  have hcont : Continuous F := continuous_projected _ Z
  have heq : (∫ θ in (0 : ℝ)..π, F θ) =
      2 * expectation (uniformVec (Cube r)) (fun u => ‖Z u‖) := integrated_projection _ Z
  have hi := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
    (hcont.intervalIntegrable 0 π) (intervalIntegrable_const (c := √T / √π + η))
    (fun θ _ => hbound θ)
  rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  have hp : π * (√T / √π) = √π * √T := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : √π ≠ 0)]
    calc
      _ = √π ^ 2 * √T := by rw [sq_sqrt pi_pos.le]
      _ = _ := by ring
  change expectation (uniformVec (Cube r)) (fun u => ‖Z u‖) ≤ √π / 2 * √T + π / 2 * η
  linarith

end WeightedMeans.Statistics.Estimation.ComplexFourier
