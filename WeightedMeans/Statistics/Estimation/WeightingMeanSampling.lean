module

public import WeightedMeans.Statistics.Estimation.WeightingMeanStatement
public import WeightedMeans.Statistics.Estimation.WeightingMeanGeometry
public import WeightedMeans.Statistics.Estimation.WeightingComplexSampling

@[expose] public section

/-! # A complex estimator of the plain mean on a random half cube

Use the observed low-half mean as a baseline. The empirical mean of the
sampled paired differences supplies the correction, after radial thresholding.
This rule and the real `halfMethod` have exactly the same observation sets.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexMeans

open Finset Real ComplexFourier
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {r m : ℕ}

/-- Observe the low end of every edge and the high end of each sampled edge. -/
def pairedMethod (t : ℝ) :
    ComplexMethod fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) :=
  fun ω y =>
    let low := fun u => y ⟨Function.update u ω.1 false, update_false_mem_seenHalf ω u⟩
    let high := fun l => y ⟨Function.update (ω.2 l) ω.1 true, update_true_mem_seenHalf ω l⟩
    cubeMean low + soft t ((∑ l, (high l - low (ω.2 l)) / 2) / (m : ℂ))

/-- Risk guarantee for the complex mean, uniform over the polydisc. -/
theorem complexMeanError_pairedMethod_le (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1) :
    complexMeanError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (pairedMethod t) x ≤
      (π / 4 + 2 * π * t + 16 * r * exp (-(m : ℝ) * t ^ 2 / 4)) / r := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hp : IsProbVec (uniformVec (Fin r)) := isProbVec_uniformVec
  have place (i : Fin r) :
      expectation (uniformVec (Fin m → Fin r → Bool)) (fun Z =>
          ‖pairedMethod t (i, Z) (fun u => x u) - cubeMean x‖ ^ 2) ≤
        ‖cap (2 * t) (contrast x i)‖ ^ 2 + 16 * exp (-(m : ℝ) * t ^ 2 / 4) := by
    rw [mean_eq_low_add_contrast x i, ← mean_paired x i]
    simp only [pairedMethod, add_sub_add_left_eq_sub]
    exact threshold_mean_le m (paired x i) (norm_paired_le hx i) ht
  rw [complexMeanError, complexSamplingError, expectation_uniformVec_prod]
  refine (expectation_mono hp.nonneg place).trans ?_
  rw [expectation_add, expectation_const_of_sum hp.sum_eq_one, expectation_uniformVec_fin,
    le_div_iff₀' (by positivity : (0 : ℝ) < r), mul_add,
    mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
  have h := contrast_energy_le hx (by positivity : 0 ≤ 2 * t)
  linarith

/-- On a real population a complex linear rule pays at least the squared error
of its real part. This holds on every design. -/
theorem real_error_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} (hp : IsProbVec p)
    (A : Ω → Finset ι) (w : (ω : Ω) → A ω → ℂ) (x : ι → ℝ) :
    samplingError p A (fun _ => uniformVec ι) (weighting fun ω u => (w ω u).re) x ≤
      complexMeanError p A (complexWeighting w) (fun u => (x u : ℂ)) := by
  unfold samplingError complexMeanError complexSamplingError weighting complexWeighting
  refine expectation_mono hp.nonneg fun ω => ?_
  have hre (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_le_sq, abs_norm]
    exact Complex.abs_re_le_norm z
  refine le_of_eq_of_le ?_ (hre _)
  simp only [Complex.sub_re, Complex.re_sum, Complex.re_mul_ofReal, Complex.ofReal_re]

/-- Every complex weighting incurs the scalar real lower bound on some signs. -/
theorem exists_complexMeanError_weighting_ge (hr : 0 < r) (room : 2 * m ≤ 2 ^ r)
    (w : (ω : Fin r × (Fin m → Fin r → Bool)) → seenHalf ω → ℂ) :
    ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
      (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 ≤
        complexMeanError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
          (complexWeighting w) (fun u => (x u : ℂ)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨x, hx, h⟩ := exists_samplingError_weighting_ge hr room (fun ω u => (w ω u).re)
  exact ⟨x, hx, h.trans (real_error_le isProbVec_uniformVec seenHalf w x)⟩

end WeightedMeans.Statistics.Estimation.ComplexMeans
