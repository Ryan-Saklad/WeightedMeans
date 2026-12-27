module

public import WeightedMeans.Statistics.Estimation.WeightingComplexSizes

@[expose] public section

/-! # One sequence of designs for two limiting comparisons

The common lower bound for all weightings approaches `1 / r`. The real and
complex comparator bounds approach respectively `(2 / π) / r` and `(π / 4) / r`.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexMeans

open Real Filter Topology ComplexFourier

/-- The finite lower bound for the half-cube example. -/
def frontier (n : ℕ) : ℝ :=
  (1 - 2 * (n ^ 4 : ℕ) / 2 ^ n ^ 8) ^ 2 /
    (1 + √((n ^ 8 : ℕ) : ℝ) + 2 * √((n ^ 4 : ℕ) : ℝ)) ^ 2

theorem fits {n : ℕ} (hn : 2 ≤ n) : 2 * n ^ 4 ≤ 2 ^ n ^ 8 := by
  calc
    _ ≤ n ^ 4 * n ^ 4 := Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
    _ = n ^ 8 := by ring
    _ ≤ _ := Nat.lt_two_pow_self.le

private theorem scaled_frontier {n : ℕ} (hn : 2 ≤ n) :
    (1 - 2 * (n : ℝ)⁻¹ ^ 4) ^ 2 / (1 + (n : ℝ)⁻¹ ^ 4 + 2 * (n : ℝ)⁻¹ ^ 2) ^ 2 /
      (n ^ 8 : ℕ) ≤ frontier n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hN : (n : ℝ) ^ 8 ≤ 2 ^ n ^ 8 := by exact_mod_cast Nat.lt_two_pow_self.le
  have share : 2 * (n : ℝ) ^ 4 / 2 ^ n ^ 8 ≤ 2 * (n : ℝ)⁻¹ ^ 4 := by
    calc
      _ ≤ 2 * (n : ℝ) ^ 4 / (n : ℝ) ^ 8 := by gcongr
      _ = _ := by field_simp
  have h0 : 0 ≤ 1 - 2 * (n : ℝ)⁻¹ ^ 4 := by
    have hn4 : 2 ≤ (n : ℝ) ^ 4 := by
      exact_mod_cast hn.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n)
    rw [sub_nonneg, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hn4
  have root_r : √((n ^ 8 : ℕ) : ℝ) = (n : ℝ) ^ 4 := by
    rw [show ((n ^ 8 : ℕ) : ℝ) = ((n : ℝ) ^ 4) ^ 2 by push_cast; ring, sqrt_sq (by positivity)]
  have root_m : √((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [show ((n ^ 4 : ℕ) : ℝ) = ((n : ℝ) ^ 2) ^ 2 by push_cast; ring, sqrt_sq (by positivity)]
  rw [frontier, root_r, root_m, Nat.cast_pow, Nat.cast_pow]
  calc
    _ = (1 - 2 * (n : ℝ)⁻¹ ^ 4) ^ 2 / (1 + (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2) ^ 2 := by
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0
      (sub_le_sub_left share _) 2) (by positivity)

/-- Any two factors below the respective thresholds fail at all sufficiently large sizes. -/
theorem eventual_gaps {c d : ℝ} (hc : c < π / 2) (hd : d < 4 / π) :
    ∀ᶠ n : ℕ in atTop, c * budget (2 / π) 4 n < frontier n ∧
      d * budget (π / 4) (2 * π) n < frontier n := by
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lower : Tendsto (fun n : ℕ =>
      (1 - 2 * (n : ℝ)⁻¹ ^ 4) ^ 2 / (1 + (n : ℝ)⁻¹ ^ 4 + 2 * (n : ℝ)⁻¹ ^ 2) ^ 2)
      atTop (𝓝 ((1 - 2 * 0 ^ 4) ^ 2 / (1 + 0 ^ 4 + 2 * 0 ^ 2) ^ 2)) :=
    ((((inv.pow 4).const_mul 2).const_sub 1).pow 2).div
      ((((inv.pow 4).const_add 1).add ((inv.pow 2).const_mul 2)).pow 2) (by norm_num)
  rw [show (1 - 2 * (0 : ℝ) ^ 4) ^ 2 / (1 + 0 ^ 4 + 2 * 0 ^ 2) ^ 2 = 1 by norm_num] at lower
  have gr : c * (2 / π) < 1 := by rw [← mul_div_assoc, div_lt_one pi_pos]; linarith
  have gc : d * (π / 4) < 1 := by linarith [(lt_div_iff₀ pi_pos).1 hd]
  filter_upwards [eventually_budget_lt 4 gr lower, eventually_budget_lt (2 * π) gc lower,
    eventually_ge_atTop 2] with n r s hn
  exact ⟨r.trans_le (scaled_frontier hn), s.trans_le (scaled_frontier hn)⟩

end WeightedMeans.Statistics.Estimation.ComplexMeans
