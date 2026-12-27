module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanCube

@[expose] public section

/-! # Testing arbitrary affine rules on a line

Project the output onto a fixed unit vector. On populations lying on that
line the result is a scalar affine rule. Averaging the risks on a population
and its negative eliminates its cross term with the offset. Thus at least
one of these two populations costs as much as the corresponding real
linear test.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

variable {k : ℕ} {Ω ι : Type*} [Fintype Ω] [Fintype ι]

private theorem projected_loss (e z : Score k) (he : ‖e‖ = 1) (s : Finset ι)
    (W : s → Score k →ₗ[ℝ] Score k) (b x : ι → ℝ) :
    (⟪e, z⟫ + ((∑ i : s, ⟪e, W i e⟫ * x i) - ∑ i, b i * x i)) ^ 2 ≤
      ‖z + ∑ i : s, W i (x i • e) - ∑ i, b i • (x i • e)‖ ^ 2 := by
  have h (v : Score k) : ⟪e, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_le_sq, abs_norm]
    simpa only [he, one_mul] using abs_real_inner_le_norm e v
  refine le_of_eq_of_le ?_ (h _)
  simp only [inner_sub_right, inner_add_right, inner_sum, map_smul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, one_pow, one_mul, mul_comm (x _), add_sub_assoc]

/-- On at least one orientation the vector risk dominates the real linear risk. -/
theorem projected_error_le_max {p : Ω → ℝ} (hp : IsProbVec p)
    (A : Ω → Finset ι) (b : Ω → ι → ℝ) (e : Score k) (he : ‖e‖ = 1)
    (z : Ω → Score k) (W : (ω : Ω) → A ω → Score k →ₗ[ℝ] Score k) (x : ι → ℝ) :
    samplingError p A b (Estimation.weighting fun ω i => ⟪e, W ω i e⟫) x ≤
      max (error k p A b (affineEstimate k z W) (fun u => x u • e))
        (error k p A b (affineEstimate k z W) (fun u => -x u • e)) := by
  let S := samplingError p A b (Estimation.weighting fun ω i => ⟪e, W ω i e⟫) x
  let U := error k p A b (affineEstimate k z W) (fun u => x u • e)
  let V := error k p A b (affineEstimate k z W) (fun u => -x u • e)
  have h : 2 * S ≤ U + V := by
    unfold S U V error samplingError Estimation.weighting affineEstimate
    rw [← expectation_const_mul, ← expectation_add]
    refine expectation_mono hp.nonneg fun ω => ?_
    have h1 := projected_loss e (z ω) he (A ω) (W ω) (b ω) x
    have h2 := projected_loss e (z ω) he (A ω) (W ω) (b ω) (fun i => -x i)
    simp only [mul_neg, sum_neg_distrib] at h2
    linarith [sq_nonneg ⟪e, z ω⟫]
  change S ≤ max U V
  linarith [le_max_left U V, le_max_right U V]

/-- The Boolean cube gives the real scalar lower bound against arbitrary
affine vector rules, with witnesses among signs times any one unit vector. -/
theorem exists_affine_error_ge {r m : ℕ} (hr : 0 < r) (room : 2 * m ≤ 2 ^ r)
    (e : Score k) (he : ‖e‖ = 1) (z : Fin r × (Fin m → Fin r → Bool) → Score k)
    (W : (ω : Fin r × (Fin m → Fin r → Bool)) → seenHalf ω → Score k →ₗ[ℝ] Score k) :
    ∃ a : (Fin r → Bool) → ℝ, (∀ u, |a u| = 1) ∧
      (1 - 2 * m / 2 ^ r) ^ 2 / (1 + √r + 2 * √m) ^ 2 ≤
        error k (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
          (fun _ => uniformVec (Fin r → Bool)) (affineEstimate k z W) (fun u => a u • e) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨x, hx, h⟩ := exists_samplingError_weighting_ge hr room (fun ω i => ⟪e, W ω i e⟫)
  have h' := h.trans (projected_error_le_max isProbVec_uniformVec seenHalf _ e he z W x)
  rcases le_max_iff.1 h' with h1 | h2
  · exact ⟨x, hx, h1⟩
  · exact ⟨fun i => -x i, fun i => (abs_neg _).trans (hx i), h2⟩

end WeightedMeans.Statistics.Estimation.EuclideanMean
