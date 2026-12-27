module

public import WeightedMeans.Statistics.Estimation.WeightingComplexThreshold
public import WeightedMeans.Foundations.Probability.Hoeffding
public import WeightedMeans.Foundations.Probability.UniformLaws
public import WeightedMeans.Statistics.Estimation.WeightingComplexLinear

@[expose] public section

/-! # Sampling error for the complex Fourier estimator

Condition on the requested coordinate. Both components of each observation
after multiplication by its conjugate phase are in the interval from −1 to 1.
Two applications of Hoeffding bound the cost of the exceptional event.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Finset Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped ComplexConjugate

private theorem threshold_point {d e : ℂ} (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖soft t d - e‖ ^ 2 ≤ ‖cap (2 * t) e‖ ^ 2 +
      4 * ((if t / √2 ≤ |(d - e).re| then 1 else 0) +
           (if t / √2 ≤ |(d - e).im| then 1 else 0)) := by
  have hall : ‖soft t d - e‖ ^ 2 ≤ 4 := by
    have h := (norm_sub_le (soft t d) e).trans (add_le_add ((norm_soft_le d ht).trans hd) he)
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)
  have hc : 0 ≤ ‖cap (2 * t) e‖ ^ 2 := sq_nonneg _
  split_ifs with hr hi hi
  · linarith
  · linarith
  · linarith
  · have hgood : ‖d - e‖ ≤ t := by
      apply le_of_sq_le_sq _ ht
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
      have hr' := pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge hr).le 2
      have hi' := pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge hi).le 2
      rw [sq_abs, div_pow, sq_sqrt (by norm_num)] at hr' hi'
      linarith
    rw [zero_add, mul_zero, add_zero, norm_cap _ (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (soft_error_le ht hgood) _

/-- The risk of radial thresholding for an iid mean, conditional on its target. -/
theorem threshold_mean_le {A : Type*} [Fintype A] [Nonempty A] (m : ℕ)
    (f : A → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let e := ∑ a, (uniformVec A a : ℂ) * f a
    let d := fun Z : Fin m → A => (∑ l, f (Z l)) / (m : ℂ)
    expectation (uniformVec (Fin m → A)) (fun Z => ‖soft t (d Z) - e‖ ^ 2) ≤
      ‖cap (2 * t) e‖ ^ 2 + 16 * exp (-(m : ℝ) * t ^ 2 / 4) := by
  classical
  intro e d
  have hp : IsProbVec (uniformVec A) := isProbVec_uniformVec
  have hZ : IsProbVec (uniformVec (Fin m → A)) := isProbVec_uniformVec
  have he : ‖e‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans_eq hp.sum_eq_one)
    intro a _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp.nonneg a)]
    exact mul_le_of_le_one_right (hp.nonneg a) (hf a)
  have hd (Z) : ‖d Z‖ ≤ 1 := by
    unfold d
    rw [norm_div, Complex.norm_natCast]
    refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (by positivity)
    exact (sum_le_sum (fun l _ => hf (Z l))).trans_eq (by simp)
  have bad (g : A → ℝ) (hg : ∀ a, |g a| ≤ 1) :
      expectation (uniformVec (Fin m → A)) (fun Z =>
          if t / √2 ≤ |(∑ l, g (Z l)) / m - expectation (uniformVec A) g| then 1 else 0) ≤
        2 * exp (-(m : ℝ) * t ^ 2 / 4) := by
    have h := eventMass_iid_abs_mean_sub_ge_le hp (g := g) (lo := -1) (hi := 1)
      (fun a _ => abs_le.1 (hg a)) m (by positivity : 0 ≤ t / √2)
    rw [tensor_uniformVec, div_pow, sq_sqrt (by norm_num),
      show -2 * (m : ℝ) * (t ^ 2 / 2) / (1 - -1) ^ 2 = -(m : ℝ) * t ^ 2 / 4 by ring] at h
    rw [expectation_ite_one_zero]
    exact h
  have hr := bad (fun a => (f a).re) (fun a => (Complex.abs_re_le_norm _).trans (hf _))
  have hi := bad (fun a => (f a).im) (fun a => (Complex.abs_im_le_norm _).trans (hf _))
  refine (expectation_mono hZ.nonneg (fun Z => threshold_point (hd Z) he ht)).trans ?_
  rw [expectation_add, expectation_const_of_sum hZ.sum_eq_one, expectation_const_mul,
    expectation_add]
  refine add_le_add le_rfl ?_
  simp only [d, e, Complex.sub_re, Complex.sub_im, Complex.div_natCast_re,
    Complex.div_natCast_im, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, expectation] at hr hi ⊢
  linarith

private theorem target_eq {r : ℕ} (x : Cube r → ℂ) (j : Fin r) :
    target x j = ∑ u, (uniformVec (Cube r) u : ℂ) * (x u * conj (letter u j)) := by
  unfold target coefficient
  exact sum_congr rfl (fun u _ => by ring)

/-- Retain the actual capped energy before charging the exceptional event. -/
theorem threshold_energy {r m : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    {x : Cube r → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1) :
    r * risk (uniformVec (Draw r m)) (thresholdMethod t) x ≤
      (∑ j, ‖cap (2 * t) (target x j)‖ ^ 2) + 16 * r * exp (-(m : ℝ) * t ^ 2 / 4) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : IsProbVec (uniformVec (Fin r)) := isProbVec_uniformVec
  have hplace (j : Fin r) :
      expectation (uniformVec (Fin m → Cube r)) (fun Z =>
        ‖thresholdMethod t (j, Z) (fun l => x (Z l)) - target x j‖ ^ 2) ≤
      ‖cap (2 * t) (target x j)‖ ^ 2 + 16 * exp (-(m : ℝ) * t ^ 2 / 4) := by
    rw [target_eq]
    refine threshold_mean_le m (fun u => x u * conj (letter u j)) (fun u => ?_) ht
    rw [norm_mul, Complex.norm_conj, norm_letter, mul_one]
    exact hx u
  rw [risk, complexSamplingError, expectation_uniformVec_prod]
  refine (mul_le_mul_of_nonneg_left (expectation_mono hp.nonneg hplace)
    (Nat.cast_nonneg r)).trans ?_
  rw [expectation_add, expectation_const_of_sum hp.sum_eq_one, expectation_uniformVec_fin,
    mul_add, mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
  exact le_of_eq (by ring)

/-- Finite-sample upper bound for the nonlinear comparison method. -/
theorem thresholdUpper : ThresholdUpper := by
  intro r m hr _ t ht x hx
  refine (threshold_energy hr ht hx).trans ?_
  have h := cap_energy_le hx (by positivity : 0 ≤ 2 * t)
  linarith

end WeightedMeans.Statistics.Estimation.ComplexFourier
