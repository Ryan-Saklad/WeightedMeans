module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanCube
public import WeightedMeans.Foundations.Probability.Hoeffding
public import WeightedMeans.Foundations.Probability.UniformLaws

@[expose] public section

/-! # Thresholding an empirical mean of vectors

A coordinate union bound makes all empirical errors smaller than `t`.
The deliberately loose Euclidean radius `k t` suffices when the dimension
is fixed and the sample size tends to infinity.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Real WeightedMeans.Foundations.LinearAlgebra
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

variable {k m : ℕ}

private theorem norm_le_dim_mul (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (x : Score k) (hx : ∀ i, |x i| ≤ t) : ‖x‖ ≤ k * t := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin k, t ^ 2 := sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (k : ℝ) * t ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by exact_mod_cast hk) (by decide))
        (sq_nonneg _)

private theorem threshold_point (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) {d e : Score k}
    (hd : ‖d‖ ≤ 1) (he : ‖e‖ ≤ 1) :
    ‖soft (k * t) d - e‖ ^ 2 ≤ ‖cap (2 * (k * t)) e‖ ^ 2 +
      4 * if ∃ i, t ≤ |(d - e) i| then 1 else 0 := by
  classical
  have ht' : 0 ≤ k * t := by positivity
  split_ifs with bad
  · have h := (norm_sub_le (soft (k * t) d) e).trans
      (add_le_add ((norm_soft_le d ht').trans hd) he)
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg ‖cap (2 * (k * t)) e‖]
  · push Not at bad
    have good := norm_le_dim_mul hk ht (d - e) (fun i => (bad i).le)
    rw [mul_zero, add_zero, norm_cap _ (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (soft_error_le ht' good) _

variable {A : Type*} [Fintype A] [Nonempty A]

private theorem deviation (hm : 0 < m) (f : A → Score k) (hf : ∀ a, ‖f a‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    eventMass (uniformVec (Fin m → A))
      {Z | ∃ i, t ≤ |(weightedSum (uniformVec (Fin m)) (fun l => f (Z l)) -
        weightedSum (uniformVec A) f) i|} ≤ 2 * k * exp (-(m : ℝ) * t ^ 2 / 2) := by
  classical
  have h := eventMass_tensor_exists_abs_mean_sub_ge_le (I := Fin m)
    (p := fun _ => uniformVec A) (fun _ => isProbVec_uniformVec)
    (F := fun (i : Fin k) _ a => f a i) (lo := -1) (hi := 1)
    (fun i _ a _ => abs_le.1 (by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ _).trans (hf a))) ht
  rw [tensor_uniformVec] at h
  simp only [Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (m : ℝ) ≠ 0)] at h
  rw [show -2 * (m : ℝ) * t ^ 2 / (1 - -1) ^ 2 = -(m : ℝ) * t ^ 2 / 2 by ring] at h
  simp only [PiLp.sub_apply, weightedSum_coordinate, expectation_uniformVec_fin]
  exact h

/-- Single-coordinate risk conditional on the sampled direction in the cube. -/
theorem threshold_mean_le (hk : 0 < k) (hm : 0 < m) (f : A → Score k)
    (hf : ∀ a, ‖f a‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    let e := weightedSum (uniformVec A) f
    let d := fun Z : Fin m → A => weightedSum (uniformVec (Fin m)) (fun l => f (Z l))
    expectation (uniformVec (Fin m → A)) (fun Z => ‖soft (k * t) (d Z) - e‖ ^ 2) ≤
      ‖cap (2 * (k * t)) e‖ ^ 2 + 8 * k * exp (-(m : ℝ) * t ^ 2 / 2) := by
  classical
  intro e d
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hZ : IsProbVec (uniformVec (Fin m → A)) := isProbVec_uniformVec
  have he : ‖e‖ ≤ 1 := norm_weightedSum_le_of_le isProbVec_uniformVec hf
  have hd (Z) : ‖d Z‖ ≤ 1 :=
    norm_weightedSum_le_of_le isProbVec_uniformVec (fun l => hf (Z l))
  refine (expectation_mono hZ.nonneg (fun Z => threshold_point hk ht (hd Z) he)).trans ?_
  rw [expectation_add, expectation_const_of_sum hZ.sum_eq_one, expectation_const_mul,
    expectation_ite_one_zero]
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (deviation hm f hf ht) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

end WeightedMeans.Statistics.Estimation.EuclideanMean
