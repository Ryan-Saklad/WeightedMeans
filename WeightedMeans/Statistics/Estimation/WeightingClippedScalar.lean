module

public import WeightedMeans.Statistics.Estimation.WeightingClippedStatement
public import WeightedMeans.Statistics.Estimation.WeightingSharp
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # Exact error of scalar soft thresholding

The two risk bounds are the scalar comparisons in Averkamp and Houdré,
*Wavelet thresholding for nonnecessarily Gaussian noise: idealism*
(2003), proof of Theorem 2.1, (2.7)–(2.8) and Remark 2.3. See also
Johnstone, *Gaussian estimation*, §2.7, p. 42, for normal means.
A pointwise min-max identity proves the comparisons simultaneously.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

private theorem towardsZero_abs_pos {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) (z : ℝ) :
    |towardsZero t (e + z) - e| = min |z - t| (max |e| (max (|z| - t) 0)) := by
  rw [abs_of_nonneg he, towardsZero]
  rcases le_total t (e + z) with hlo | hlo
  · rw [min_eq_right (by linarith : 0 ≤ e + z + t),
      max_eq_left (by linarith : 0 ≤ e + z - t),
      show e + z - t + 0 - e = z - t by ring]
    refine (min_eq_left (abs_le.mpr ⟨?_, ?_⟩)).symm
    · linarith [le_max_left e (max (|z| - t) 0)]
    · exact (sub_le_sub (le_abs_self z) le_rfl).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  rw [max_eq_right (by linarith : e + z - t ≤ 0), zero_add,
    abs_of_nonpos (by linarith : z - t ≤ 0)]
  rcases le_total (e + z + t) 0 with hhi | hhi
  · rw [min_eq_left hhi, abs_of_nonpos (by linarith : e + z + t - e ≤ 0),
      abs_of_nonpos (by linarith : z ≤ 0), max_eq_left (by linarith : 0 ≤ -z - t),
      max_eq_right (by linarith : e ≤ -z - t), min_eq_right (by linarith : -z - t ≤ -(z - t))]
    ring
  · have hh : |z| - t ≤ e := by
      rw [sub_le_iff_le_add, abs_le]
      constructor <;> linarith
    rw [min_eq_right hhi, zero_sub, abs_neg, abs_of_nonneg he,
      max_eq_left (max_le hh he), min_eq_right (by linarith : e ≤ -(z - t))]

/-- Absolute error is the larger of signal size and excess magnitude,
capped at the absolute error on the outer branch in the signal direction. -/
theorem towardsZero_abs_identity {t : ℝ} (ht : 0 ≤ t) (e z : ℝ) :
    |towardsZero t (e + z) - e| =
      min |z - (if 0 ≤ e then t else -t)| (max |e| (max (|z| - t) 0)) := by
  split_ifs with he
  · exact towardsZero_abs_pos ht he z
  have hs : towardsZero t (-e + -z) = -towardsZero t (e + z) := by
    simp only [towardsZero, max_def, min_def]
    split_ifs <;> linarith
  have h := towardsZero_abs_pos ht (by linarith : 0 ≤ -e) (-z)
  rw [hs, show -towardsZero t (e + z) - -e = -(towardsZero t (e + z) - e) by ring,
    show -z - t = -(z - -t) by ring] at h
  simpa only [abs_neg] using h

/-- The two risk bounds hold for every finite centered noise law. -/
theorem towardsZero_risk {α : Type*} [Fintype α] {w z : α → ℝ} (hw : IsProbVec w)
    (hz : expectation w z = 0) {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    expectation w (fun a => (towardsZero t (e + z a) - e) ^ 2) ≤
      min (e ^ 2 + expectation w (fun a => max (|z a| - t) 0 ^ 2))
        (t ^ 2 + expectation w (fun a => z a ^ 2)) := by
  refine le_min ?_ ?_
  · rw [← expectation_const_of_sum hw.sum_eq_one (e ^ 2), ← expectation_add]
    refine expectation_mono hw.nonneg fun a => ?_
    rw [← sq_abs, towardsZero_abs_identity ht]
    refine (pow_le_pow_left₀ (le_min (abs_nonneg _)
      ((abs_nonneg e).trans (le_max_left _ _))) (min_le_right _ _) 2).trans ?_
    rcases le_total |e| (max (|z a| - t) 0) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · let d := if 0 ≤ e then t else -t
    have hd : d ^ 2 = t ^ 2 := by unfold d; split_ifs <;> simp
    calc
      _ ≤ expectation w (fun a => (z a - d) ^ 2) :=
        expectation_mono hw.nonneg fun a => sq_le_sq.mpr (by
          rw [towardsZero_abs_identity ht]
          exact min_le_left _ _)
      _ = _ := by
        rw [expectation_sq_sub hw.sum_eq_one, variance_eq_sub hw.sum_eq_one, hz,
          zero_sub, neg_sq, hd]
        ring

theorem thresholdRisk : ThresholdRisk towardsZero := by
  intro α _ w hw z hz t ht e
  exact towardsZero_risk hw hz ht e

theorem towardsZero_risk_le {α : Type*} [Fintype α] {w z : α → ℝ} (hw : IsProbVec w)
    (hz : expectation w z = 0) {t V : ℝ} (ht : 0 ≤ t)
    (hV : expectation w (fun a => z a ^ 2) ≤ V) (e : ℝ) :
    expectation w (fun a => (towardsZero t (e + z a) - e) ^ 2) ≤
      min (e ^ 2) (t ^ 2 + V) + expectation w (fun a => max (|z a| - t) 0 ^ 2) := by
  have h := towardsZero_risk hw hz ht e
  rw [← min_add_add_right]
  refine le_min (h.trans (min_le_left _ _)) ((h.trans (min_le_right _ _)).trans ?_)
  exact (add_le_add le_rfl hV).trans
    (le_add_of_nonneg_right (expectation_nonneg hw.nonneg fun _ => sq_nonneg _))

end WeightedMeans.Statistics.Estimation
