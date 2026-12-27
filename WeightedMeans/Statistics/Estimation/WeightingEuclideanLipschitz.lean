module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanCube

@[expose] public section

/-! # Stability of the observed-edge estimator

The baseline has Lipschitz constant one in the supremum norm on observed
vectors. The same holds for the mean of the sampled half-differences. A
bound of two for radial soft thresholding suffices for the comparison
with noisy empirical block means.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open WeightedMeans.Foundations.LinearAlgebra WeightedMeans.Foundations.Probability

private theorem soft_ordered {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (x y : E) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖soft t x - soft t y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ t
  · simp [soft, hx, hxy.trans hx]
  have hx0 := ht.trans_lt (lt_of_not_ge hx)
  let a := 1 - t / ‖x‖
  have ha : 0 ≤ a := sub_nonneg.2 ((div_le_one hx0).2 (lt_of_not_ge hx).le)
  have ha' : a ≤ 1 := sub_le_self _ (by positivity)
  by_cases hy : ‖y‖ ≤ t
  · rw [soft, soft, ite_eq_right hx, ite_eq_left hy, sub_zero, norm_smul, Real.norm_of_nonneg ha]
    have h : a * ‖x‖ = ‖x‖ - t := by unfold a; field_simp
    change a * ‖x‖ ≤ _
    linarith [norm_sub_norm_le x y, norm_nonneg (x - y)]
  have hy0 := ht.trans_lt (lt_of_not_ge hy)
  let b := 1 - t / ‖y‖
  have hb : b ≤ a := sub_le_sub_left (div_le_div_of_nonneg_left ht hy0 hxy) _
  have h1 : ‖a • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha'
  have h2 : ‖(a - b) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hb)]
    have heq : (a - b) * ‖y‖ = t / ‖x‖ * (‖x‖ - ‖y‖) := by
      unfold a b
      field_simp
      ring
    rw [heq]
    exact (mul_le_of_le_one_left (sub_nonneg.2 hxy) (sub_nonneg.1 ha)).trans
      (norm_sub_norm_le x y)
  rw [soft, soft, ite_eq_right hx, ite_eq_right hy]
  calc
    _ = ‖a • (x - y) + (a - b) • y‖ := by
      rw [smul_sub, sub_smul a b, sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem soft_distance_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) (x y : E) : ‖soft t x - soft t y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact soft_ordered ht x y h
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact soft_ordered ht y x h

variable {k r m : ℕ}

/-- A uniform Lipschitz bound in the supremum norm on the observed vectors. -/
theorem lipschitz_pairedMethod (k : ℕ) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t)
    (ω : Fin r × (Fin m → Fin r → Bool)) : LipschitzWith 3 (pairedMethod k t ω) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hlow (u) : ‖low ω x u - low ω y u‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) _
  have hpair (l) : ‖samplePair ω x l - samplePair ω y l‖ ≤ ‖x - y‖ := by
    let a : seenHalf ω := ⟨Function.update (ω.2 l) ω.1 true, update_true_mem_seenHalf ω l⟩
    have hu : ‖x a - y a‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) _
    rw [samplePair, samplePair, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num),
      sub_sub_sub_comm]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add hu (hlow (ω.2 l)))) (by norm_num : (0 : ℝ) ≤ 2⁻¹)).trans_eq (by ring)
  have h1 : ‖weightedSum (uniformVec (Fin r → Bool)) (low ω x) -
      weightedSum (uniformVec (Fin r → Bool)) (low ω y)‖ ≤ ‖x - y‖ := by
    rw [← weightedSum_sub_right]
    exact norm_weightedSum_le_of_le isProbVec_uniformVec hlow
  have h2 : ‖weightedSum (uniformVec (Fin m)) (samplePair ω x) -
      weightedSum (uniformVec (Fin m)) (samplePair ω y)‖ ≤ ‖x - y‖ := by
    rw [← weightedSum_sub_right]
    exact norm_weightedSum_le_of_le isProbVec_uniformVec hpair
  rw [pairedMethod, pairedMethod, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add h1 ((soft_distance_le ht _ _).trans
    (mul_le_mul_of_nonneg_left h2 zero_le_two))).trans ?_)
  push_cast
  linarith

end WeightedMeans.Statistics.Estimation.EuclideanMean
