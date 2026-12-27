module

public import WeightedMeans.Statistics.Estimation.WeightingComplexProjection

@[expose] public section

/-! # Complex coefficients with real independent signs

An individual real projection of a Rademacher series with complex coefficients
can carry all of its variance. The variances of two perpendicular projections
always add to the squared norm of the coefficient vector. Bounding their mean
before integrating over directions gives the circular Gaussian constant even
for an anisotropic series.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexMeans

open Finset Real MeasureTheory ComplexFourier
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {ι : Type*} [Fintype ι]

/-- A complex linear combination of independent real signs. -/
def signSeries (c : ι → ℂ) (u : ι → Bool) : ℂ :=
  ∑ j, c j * ((boolSign (u j) : ℝ) : ℂ)

private theorem perpendicular_sqrt {A B T : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (ht : A + B = T) :
    √(2 / π) * √A + √(2 / π) * √B ≤ 2 * (√T / √π) := by
  have hc : √A + √B ≤ √(2 * T) := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht' : 0 ≤ T := ht ▸ add_nonneg ha hb
    rw [sq_sqrt (by positivity)]
    linarith [sq_sqrt ha, sq_sqrt hb, sq_nonneg (√A - √B)]
  calc
    _ = √(2 / π) * (√A + √B) := (mul_add _ _ _).symm
    _ ≤ √(2 / π) * √(2 * T) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [sqrt_div (by norm_num), sqrt_mul (by norm_num)]
      calc
        _ = √2 ^ 2 * (√T / √π) := by ring
        _ = _ := by rw [sq_sqrt (by norm_num)]

private theorem projected_pair [DecidableEq ι] (c : ι → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ i, ‖c i‖ ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => |(signSeries c u).im|) +
      expectation (uniformVec (ι → Bool)) (fun u => |(signSeries c u).re|) ≤
        2 * (√(∑ i, ‖c i‖ ^ 2) / √π + η) := by
  have hi := expectation_uniformVec_abs_sign_sum_le (fun i => (c i).im) hη
    (fun i => (Complex.abs_im_le_norm _).trans (hc i))
  have hr := expectation_uniformVec_abs_sign_sum_le (fun i => (c i).re) hη
    (fun i => (Complex.abs_re_le_norm _).trans (hc i))
  have ht : ∑ i, (c i).im ^ 2 + ∑ i, (c i).re ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    rw [add_comm]
    simp only [Complex.sq_norm, Complex.normSq_apply, sum_add_distrib]
    simp only [sq]
  have hs := perpendicular_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) ht
  simp only [signSeries, Complex.im_sum, Complex.re_sum, Complex.im_mul_ofReal,
    Complex.re_mul_ofReal]
  linarith

/-- The complex Rademacher comparison with the circular Gaussian constant. -/
theorem expected_norm_signSeries_le [DecidableEq ι] (c : ι → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ i, ‖c i‖ ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => ‖signSeries c u‖) ≤
      √π / 2 * √(∑ i, ‖c i‖ ^ 2) + π / 2 * η := by
  let p := uniformVec (ι → Bool)
  let Z := signSeries c
  let W := fun u => Z u * Complex.I
  let T := ∑ i, ‖c i‖ ^ 2
  have hbound (θ : ℝ) :
      projected p Z θ + projected p W θ ≤ 2 * (√T / √π + η) := by
    let φ := Complex.exp (θ * Complex.I)
    have hφ : ‖φ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h := projected_pair (fun i => φ * c i) hη (fun i => by
      rw [norm_mul, hφ, one_mul]
      exact hc i)
    have heq (u) : signSeries (fun i => φ * c i) u = φ * Z u := by
      unfold Z signSeries
      simp only [mul_sum, mul_assoc]
    simp only [heq, norm_mul, hφ, one_mul] at h
    have hW (u) : (φ * W u).im = (φ * Z u).re := by
      rw [show W u = Z u * Complex.I from rfl, ← mul_assoc, Complex.mul_I_im]
    unfold projected
    change expectation p (fun u => |(φ * Z u).im|) +
      expectation p (fun u => |(φ * W u).im|) ≤ _
    simp only [hW]
    exact h
  have hi := (continuous_projected p Z).intervalIntegrable (μ := volume) 0 π
  have hr := (continuous_projected p W).intervalIntegrable (μ := volume) 0 π
  have h := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le (hi.add hr)
    (intervalIntegrable_const (c := 2 * (√T / √π + η))) (fun θ _ => hbound θ)
  rw [intervalIntegral.integral_add hi hr, integrated_projection, integrated_projection,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have hW (u) : ‖W u‖ = ‖Z u‖ := by simp [W]
  simp only [hW] at h
  have hp : π * (√T / √π) = √π * √T := by
    rw [← mul_div_assoc, div_eq_iff (by positivity : √π ≠ 0)]
    calc
      _ = √π ^ 2 * √T := by rw [sq_sqrt pi_pos.le]
      _ = _ := by ring
  change expectation p (fun u => ‖Z u‖) ≤ √π / 2 * √T + π / 2 * η
  linarith

end WeightedMeans.Statistics.Estimation.ComplexMeans
