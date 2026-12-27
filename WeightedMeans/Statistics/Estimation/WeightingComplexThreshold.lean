module

public import WeightedMeans.Statistics.Estimation.WeightingComplexProjection

@[expose] public section

/-! # Radial thresholding and truncated Fourier energy

The estimator shrinks the empirical coefficient by a radial distance at most `t`.
An empirical error of at most `t` guarantees a squared loss bounded by the true
squared coefficient truncated at `(2t)²`. The fourth-root projection estimate
controls the sum of these truncated quantities.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Finset Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped ComplexConjugate

theorem norm_soft_le (d : ℂ) {t : ℝ} (ht : 0 ≤ t) : ‖soft t d‖ ≤ ‖d‖ := by
  unfold soft
  split
  · simp
  · rename_i h
    have hd := lt_of_not_ge h
    have ha := (div_le_one (ht.trans_lt hd)).2 hd.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ha)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))

private theorem squared_distance (d e : ℂ) (a : ℝ) :
    ‖((1 - a : ℝ) : ℂ) * d - e‖ ^ 2 =
      (1 - a) * ‖d - e‖ ^ 2 + a * ‖e‖ ^ 2 - a * (1 - a) * ‖d‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

theorem soft_error_le {d e : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : ‖d - e‖ ≤ t) :
    ‖soft t d - e‖ ≤ min ‖e‖ (2 * t) := by
  by_cases hd : ‖d‖ ≤ t
  · have he : ‖e‖ ≤ 2 * t := by
      have h' := norm_sub_le d (d - e)
      rw [sub_sub_cancel] at h'
      linarith
    simp [soft, hd, he]
  have htd := lt_of_not_ge hd
  have hd0 := ht.trans_lt htd
  let a := t / ‖d‖
  have ha : 0 ≤ a := div_nonneg ht hd0.le
  have ha' : a ≤ 1 := (div_le_one hd0).2 htd.le
  have hat : a * ‖d‖ = t := div_mul_cancel₀ t hd0.ne'
  rw [soft, ite_eq_right hd]
  apply le_min
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [squared_distance]
    have hb : ‖d - e‖ ^ 2 ≤ a * ‖d‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
      rw [sq, sq, ← mul_assoc, hat]
      exact mul_le_mul_of_nonneg_left htd.le ht
    change (1 - a) * ‖d - e‖ ^ 2 + a * ‖e‖ ^ 2 - a * (1 - a) * ‖d‖ ^ 2 ≤ _
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 ha'),
      mul_le_of_le_one_left (sq_nonneg ‖e‖) ha']
  · have hd' : ‖((1 - a : ℝ) : ℂ) * d - d‖ = t := by
      rw [show ((1 - a : ℝ) : ℂ) * d - d = -(a : ℂ) * d by push_cast; ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha, hat]
    calc
      _ = ‖(((1 - a : ℝ) : ℂ) * d - d) + (d - e)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- Project a coefficient onto the closed disk of radius `s`. -/
def cap (s : ℝ) (e : ℂ) : ℂ :=
  if ‖e‖ ≤ s then e else ((s / ‖e‖ : ℝ) : ℂ) * e

theorem norm_cap (e : ℂ) {s : ℝ} (hs : 0 ≤ s) : ‖cap s e‖ = min ‖e‖ s := by
  unfold cap
  split
  · rename_i he
    exact (min_eq_left he).symm
  · rename_i he
    have h := lt_of_not_ge he
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (hs.trans_lt h).ne', min_eq_right h.le]

theorem cap_square_le (e : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖cap s e‖ ^ 2 ≤ (conj (cap s e) * e).re := by
  rw [norm_cap e hs]
  unfold cap
  split
  · rename_i he
    rw [min_eq_left he, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · rename_i he
    have h := lt_of_not_ge he
    rw [min_eq_right h.le, map_mul, Complex.conj_ofReal, mul_assoc, mul_comm (conj e),
      Complex.mul_conj, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      sq, sq, ← mul_assoc, div_mul_cancel₀ _ (hs.trans_lt h).ne']
    exact mul_le_mul_of_nonneg_left h.le hs

variable {r : ℕ}

/-- Interaction of any coefficient sequence with the common population. -/
theorem target_dual (x : Cube r → ℂ) (c : Fin r → ℂ) :
    (∑ j, (conj (c j) * target x j).re) =
      expectation (uniformVec (Cube r)) fun u => (x u * conj (∑ j, c j * letter u j)).re := by
  simp only [target, coefficient, mul_sum, Complex.re_sum, expectation, map_sum, map_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.re_ofReal_mul]
  congr 1
  ring

/-- The total squared modulus after radial truncation at radius `s`. -/
theorem cap_energy_le {x : Cube r → ℂ} (hx : ∀ u, ‖x u‖ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∑ j, ‖cap s (target x j)‖ ^ 2 ≤ π / 4 + π * s := by
  let c := fun j => cap s (target x j)
  let T := ∑ j, ‖c j‖ ^ 2
  have hc (j) : ‖c j‖ ≤ s := by unfold c; rw [norm_cap _ hs]; exact min_le_right _ _
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have h : T ≤ √π / 2 * √T + π / 2 * s := by
    calc
      T ≤ ∑ j, (conj (c j) * target x j).re := sum_le_sum (fun j _ => cap_square_le _ hs)
      _ = _ := target_dual x c
      _ ≤ expectation (uniformVec (Cube r)) (fun u => ‖∑ j, c j * letter u j‖) := by
        refine expectation_mono isProbVec_uniformVec.nonneg fun u => ?_
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_of_le_one_left (norm_nonneg _) (hx _)
      _ ≤ _ := expected_norm_fourthRoots_le c hs hc
  change T ≤ _
  have hsq := sq_nonneg (√T - √π / 2)
  nlinarith [sq_sqrt hT, sq_sqrt pi_pos.le]

end WeightedMeans.Statistics.Estimation.ComplexFourier
