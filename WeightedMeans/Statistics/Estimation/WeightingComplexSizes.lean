module

public import WeightedMeans.Statistics.Estimation.WeightingComplexFourierStatement
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

@[expose] public section

/-! # Separation of the finite Fourier risk bounds

For `r = n ^ 8`, `m = n ^ 4` and threshold `1 / n`, the bounds multiplied
by `r` have a limiting separation for each comparison factor below `4 / π`.
The polynomial prefactor of the exceptional event costs only the fourth
power of `n ^ 2` against a geometric decay in `n ^ 2`.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Filter Real Topology

theorem sample_fits (n : ℕ) : n ^ 4 ≤ 4 ^ n ^ 8 := by
  calc
    _ ≤ (n ^ 4) ^ 2 := Nat.le_self_pow (by decide) _
    _ = n ^ 8 := by ring
    _ ≤ 2 ^ n ^ 8 := Nat.lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _

private theorem scaled_lower {n : ℕ} (hn : 1 ≤ n) :
    (1 - (n : ℝ)⁻¹ ^ 4) ^ 2 / (1 + (n : ℝ)⁻¹ ^ 2) ^ 2 / (n ^ 8 : ℕ) ≤
      (1 - ((n ^ 4 : ℕ) : ℝ) / 4 ^ n ^ 8) ^ 2 /
        (√((n ^ 8 : ℕ) : ℝ) + √((n ^ 4 : ℕ) : ℝ)) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hN : (n : ℝ) ^ 8 ≤ 4 ^ n ^ 8 := by
    exact_mod_cast (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4)
      (n ^ 8)))
  have share : (n : ℝ) ^ 4 / 4 ^ n ^ 8 ≤ (n : ℝ)⁻¹ ^ 4 := by
    calc
      _ ≤ (n : ℝ) ^ 4 / (n : ℝ) ^ 8 := by gcongr
      _ = _ := by field_simp
  have h0 : 0 ≤ 1 - (n : ℝ)⁻¹ ^ 4 :=
    sub_nonneg.2 (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn'))
  have root_r : √((n ^ 8 : ℕ) : ℝ) = (n : ℝ) ^ 4 := by
    rw [show ((n ^ 8 : ℕ) : ℝ) = ((n : ℝ) ^ 4) ^ 2 by push_cast; ring, sqrt_sq (by positivity)]
  have root_m : √((n ^ 4 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by
    rw [show ((n ^ 4 : ℕ) : ℝ) = ((n : ℝ) ^ 2) ^ 2 by push_cast; ring, sqrt_sq (by positivity)]
  rw [root_r, root_m, Nat.cast_pow, Nat.cast_pow]
  calc
    _ = (1 - (n : ℝ)⁻¹ ^ 4) ^ 2 / ((n : ℝ) ^ 4 + (n : ℝ) ^ 2) ^ 2 := by
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ h0
      (sub_le_sub_left share _) 2) (by positivity)

/-- A common finite budget for thresholded estimators on the growing cubes. -/
def budget (K a : ℝ) (n : ℕ) : ℝ :=
  (K + a * (1 / (n : ℝ)) +
    16 * (n ^ 8 : ℕ) * exp (-((n ^ 4 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 / 4)) / (n ^ 8 : ℕ)

/-- A polynomial sample size makes the exceptional event negligible in the
comparison with any lower bound asymptotic to the reciprocal dimension. -/
theorem eventually_budget_lt {K c : ℝ} (a : ℝ) (hc : c * K < 1) {L : ℕ → ℝ}
    (lower : Tendsto L atTop (𝓝 1)) :
    ∀ᶠ n : ℕ in atTop, c * budget K a n < L n / (n ^ 8 : ℕ) := by
  let q := exp (-1 / 4)
  have hq : |q| < 1 := by
    unfold q
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    norm_num
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have upper : Tendsto (fun n : ℕ => c * (K + a * (n : ℝ)⁻¹ +
      16 * (((n ^ 2 : ℕ) : ℝ) ^ 4 * q ^ n ^ 2))) atTop
      (𝓝 (c * (K + a * 0 + 16 * 0))) :=
    (((inv.const_mul a).const_add K).add
      (((tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 hq).comp
        (tendsto_pow_atTop two_ne_zero)).const_mul 16)).const_mul c
  have gap : c * (K + a * 0 + 16 * 0) < 1 := by simpa using hc
  filter_upwards [upper.eventually_lt lower gap, eventually_ge_atTop 1] with n h hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < (n ^ 8 : ℕ) := by push_cast; positivity
  have hq' : exp (-((n ^ 4 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 / 4) = q ^ n ^ 2 := by
    unfold q
    rw [← exp_nat_mul]
    congr 1
    push_cast
    field_simp
  unfold budget
  rw [hq', ← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ hp'
  convert h using 1
  push_cast
  ring

/-- Every sufficiently large size beats any fixed smaller factor. -/
theorem eventually_separates {c : ℝ} (hc : c < 4 / π) :
    ∀ᶠ n : ℕ in atTop,
      c * ((π / 4 + 2 * π * (1 / (n : ℝ)) +
         16 * (n ^ 8 : ℕ) * exp (-((n ^ 4 : ℕ) : ℝ) * (1 / (n : ℝ)) ^ 2 / 4)) / (n ^ 8 : ℕ)) <
        (1 - ((n ^ 4 : ℕ) : ℝ) / 4 ^ n ^ 8) ^ 2 /
          (√((n ^ 8 : ℕ) : ℝ) + √((n ^ 4 : ℕ) : ℝ)) ^ 2 := by
  have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have lower : Tendsto (fun n : ℕ =>
      (1 - (n : ℝ)⁻¹ ^ 4) ^ 2 / (1 + (n : ℝ)⁻¹ ^ 2) ^ 2) atTop
      (𝓝 ((1 - 0 ^ 4) ^ 2 / (1 + 0 ^ 2) ^ 2)) :=
    (((inv.pow 4).const_sub 1).pow 2).div (((inv.pow 2).const_add 1).pow 2) (by norm_num)
  have gap : c * (π / 4) < 1 := by linarith [(lt_div_iff₀ pi_pos).1 hc]
  rw [show (1 - (0 : ℝ) ^ 4) ^ 2 / (1 + 0 ^ 2) ^ 2 = 1 by norm_num] at lower
  filter_upwards [eventually_budget_lt (2 * π) gap lower, eventually_ge_atTop 1] with n h hn
  exact h.trans_le (scaled_lower hn)

end WeightedMeans.Statistics.Estimation.ComplexFourier
