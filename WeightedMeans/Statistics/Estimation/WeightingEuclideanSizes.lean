module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanExactRisk
public import WeightedMeans.Statistics.Estimation.WeightingMeanSizes

@[expose] public section

/-! # One sequence of designs for all fixed vector dimensions

Choose the Boolean cube dimension `n⁸`, sample size `n⁴` and coordinate
deviation threshold `1/n`. The same real affine obstruction works in every
dimension, while the risk bound after multiplication by the cube dimension
converges to the rank-dependent efficiency.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Real Filter Topology

private theorem eventually_frontier_gt {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    ∀ᶠ n : ℕ in atTop, z / (n ^ 8 : ℕ) < ComplexMeans.frontier n := by
  have h : z * (π / 2) < π / 2 := mul_lt_of_lt_one_left (by positivity) hz'
  filter_upwards [ComplexMeans.eventual_gaps h (by positivity : (0 : ℝ) < 4 / π)] with n gap
  refine lt_of_le_of_lt ?_ gap.1
  rw [ComplexFourier.budget, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    z = z * (π / 2) * (2 / π) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
      (by positivity)

/-- Every strict factor fails at all sufficiently large sizes, with an
explicit risk budget and one sampling sequence independent of the dimension. -/
theorem eventual_separation {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : c < 1 / efficiency k) :
    ∀ᶠ n : ℕ in atTop,
      max c 0 * comparisonRisk k (n ^ 8) (n ^ 4) (1 / (n : ℝ)) < ComplexMeans.frontier n := by
  have he := efficiency_pos hk
  have h := (lt_div_iff₀ he).1 (max_lt hc (by positivity))
  obtain ⟨z, hz, hz'⟩ := exists_between h
  have hz0 := (mul_nonneg (le_max_right c 0) he.le).trans hz.le
  let a := 4 * (k : ℝ) * chiMean k / √(2 / π)
  let q := exp (-1 / 2)
  have hq : |q| < 1 := by
    unfold q
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    norm_num
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have upper : Tendsto (fun n : ℕ => max c 0 * (efficiency k + a * (n : ℝ)⁻¹ +
      (8 * k) * (((n ^ 2 : ℕ) : ℝ) ^ 4 * q ^ n ^ 2))) atTop
      (𝓝 (max c 0 * (efficiency k + a * 0 + (8 * k) * 0))) :=
    (((inv.const_mul a).const_add (efficiency k)).add
      (((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hq).comp
        (tendsto_pow_atTop two_ne_zero)).const_mul (8 * (k : ℝ)))).const_mul (max c 0)
  have hu : max c 0 * (efficiency k + a * 0 + (8 * k) * 0) < z := by simpa using hz
  filter_upwards [upper.eventually (gt_mem_nhds hu), eventually_frontier_gt hz0 hz',
      eventually_gt_atTop 0] with n hu' hf hn
  have hp : (0 : ℝ) < n := by positivity
  have hp' : (0 : ℝ) < (n ^ 8 : ℕ) := by positivity
  have hq' : exp (-((n ^ 4 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 / 2) = q ^ n ^ 2 := by
    unfold q
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  refine lt_trans ?_ hf
  rw [lt_div_iff₀ hp', comparisonRisk, hq']
  change max c 0 * (efficiency k + a * (n : ℝ)⁻¹ +
    (8 * k) * (((n ^ 2 : ℕ) : ℝ) ^ 4 * q ^ n ^ 2)) < z at hu'
  refine lt_of_eq_of_lt ?_ hu'
  unfold a
  push_cast
  field_simp

end WeightedMeans.Statistics.Estimation.EuclideanMean
