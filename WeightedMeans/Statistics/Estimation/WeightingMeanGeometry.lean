module

public import WeightedMeans.Statistics.Estimation.WeightingComplexThreshold
public import WeightedMeans.Statistics.Estimation.WeightingMeanProjection
public import WeightedMeans.Statistics.Estimation.WeightingSharp

@[expose] public section

/-! # Paired differences on the Boolean cube

The two ends of a sampled edge are both seen. Their half-difference estimates
the coordinate imbalance, and the full mean is the observed low-half mean plus
that imbalance. Radial truncation controls the sum of the squared imbalances.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexMeans

open Finset Real ComplexFourier
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped ComplexConjugate

variable {r : ℕ}

/-- The mean over all units. -/
def cubeMean (x : (Fin r → Bool) → ℂ) : ℂ :=
  ∑ u, (uniformVec (Fin r → Bool) u : ℂ) * x u

/-- The Fourier coefficient of the real sign at coordinate `i`. -/
def contrast (x : (Fin r → Bool) → ℂ) (i : Fin r) : ℂ :=
  cubeMean (fun u => x u * ((boolSign (u i) : ℝ) : ℂ))

/-- Half of the increment from the low to the high end of an edge. -/
def paired (x : (Fin r → Bool) → ℂ) (i : Fin r) (u : Fin r → Bool) : ℂ :=
  (x (Function.update u i true) - x (Function.update u i false)) / 2

theorem norm_paired_le {x : (Fin r → Bool) → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1)
    (i : Fin r) (u : Fin r → Bool) : ‖paired x i u‖ ≤ 1 := by
  rw [paired, norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
  exact (norm_sub_le _ _).trans ((add_le_add (hx _) (hx _)).trans_eq (by norm_num))

private theorem halves (x : (Fin r → Bool) → ℂ) (i : Fin r) :
    let low := cubeMean (fun u => x (Function.update u i false))
    let high := cubeMean (fun u => x (Function.update u i true))
    cubeMean x = low + contrast x i ∧ high = low + 2 * contrast x i := by
  have hr := halfCube_mean_identities (fun u => (x u).re) i
  have hi := halfCube_mean_identities (fun u => (x u).im) i
  simp only [two_mul] at hr hi
  constructor <;> apply Complex.ext <;>
    simp only [cubeMean, contrast, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.add_re,
      Complex.add_im, two_mul]
  · exact hr.1
  · exact hi.1
  · exact hr.2
  · exact hi.2

theorem mean_paired (x : (Fin r → Bool) → ℂ) (i : Fin r) :
    cubeMean (paired x i) = contrast x i := by
  have h : cubeMean (paired x i) = (cubeMean (fun u => x (Function.update u i true)) -
      cubeMean (fun u => x (Function.update u i false))) / 2 := by
    simp only [cubeMean, paired, mul_div_assoc', mul_sub, ← sum_div, sum_sub_distrib]
  rw [h, (halves x i).2]
  ring

theorem mean_eq_low_add_contrast (x : (Fin r → Bool) → ℂ) (i : Fin r) :
    cubeMean x = cubeMean (fun u => x (Function.update u i false)) + contrast x i :=
  (halves x i).1

private theorem contrast_dual (x : (Fin r → Bool) → ℂ) (c : Fin r → ℂ) :
    (∑ i, (conj (c i) * contrast x i).re) =
      expectation (uniformVec (Fin r → Bool)) fun u => (x u * conj (signSeries c u)).re := by
  simp only [contrast, cubeMean, signSeries, mul_sum, Complex.re_sum, expectation, map_sum,
    map_mul, Complex.conj_ofReal]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun i _ => ?_
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

/-- The joint budget for the truncated coordinate contrasts. -/
theorem contrast_energy_le {x : (Fin r → Bool) → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, ‖cap s (contrast x i)‖ ^ 2 ≤ π / 4 + π * s := by
  let c := fun i => cap s (contrast x i)
  let T := ∑ i, ‖c i‖ ^ 2
  have hc (i) : ‖c i‖ ≤ s := by unfold c; rw [norm_cap _ hs]; exact min_le_right _ _
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h : T ≤ √π / 2 * √T + π / 2 * s := by
    calc
      T ≤ ∑ i, (conj (c i) * contrast x i).re := sum_le_sum (fun i _ => cap_square_le _ hs)
      _ = _ := contrast_dual x c
      _ ≤ expectation (uniformVec (Fin r → Bool)) (fun u => ‖signSeries c u‖) := by
        refine expectation_mono isProbVec_uniformVec.nonneg fun u => ?_
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (hx _)
      _ ≤ _ := expected_norm_signSeries_le c hs hc
  change T ≤ _
  have hsq := sq_nonneg (√T - √π / 2)
  nlinarith [sq_sqrt hT, sq_sqrt pi_pos.le]

end WeightedMeans.Statistics.Estimation.ComplexMeans
