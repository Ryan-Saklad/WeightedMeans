module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanStatement
public import WeightedMeans.Foundations.Probability.GaussianSigns
public import WeightedMeans.Foundations.Probability.StdGaussianCore
public import Mathlib.Tactic

@[expose] public section

/-! # Dimension-dependent constants for Euclidean estimation

The standard Gaussian radius gives the constants in the rank-constrained
positive semidefinite Grothendieck theorem of Briët, de Oliveira Filho and
Vallentin. The chi-mean recurrence from StatsMLlib gives the gamma-function
formula once the one-dimensional integral is known.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

variable {k : ℕ}

theorem chiMean_pos (hk : 0 < k) : 0 < chiMean k :=
  integral_norm_stdGaussian_euclideanSpace_pos hk

theorem efficiency_pos (hk : 0 < k) : 0 < efficiency k :=
  div_pos (pow_pos (chiMean_pos hk) _) (by positivity)

theorem chiMean_mul_succ (hk : 0 < k) : chiMean k * chiMean (k + 1) = k :=
  integral_norm_stdGaussian_euclideanSpace_mul_succ hk

/-- Projecting a vector against standard Gaussian directions measures its length. -/
theorem integral_abs_inner (v : Score k) :
    (∫ g, |⟪v, g⟫| ∂stdGaussian (Score k)) = √(2 / π) * ‖v‖ := by
  let L : StrongDual ℝ (Score k) := innerSL ℝ v
  have hL : ‖L‖ = ‖v‖ := innerSL_apply_norm ℝ v
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Score k)) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL] at h
  have hi := integral_abs_gaussianReal_zero (‖v‖ ^ 2).toNNReal
  rw [← h, integral_map L.continuous.measurable.aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (sq_nonneg _), sqrt_sq (norm_nonneg _)] at hi
  exact hi

theorem chiMean_one : chiMean 1 = √(2 / π) := by
  let v : Score 1 := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  have h (g : Score 1) : |⟪v, g⟫| = ‖g‖ := by
    simp [v, EuclideanSpace.inner_single_left, EuclideanSpace.norm_eq, sqrt_sq_eq_abs]
  have hi := integral_abs_inner v
  simp only [h, hv, mul_one] at hi
  exact hi

/-- The usual gamma-function formula for the mean Gaussian length. -/
theorem chiMean_eq_gamma (hk : 0 < k) :
    chiMean k = √2 * Gamma (((k : ℝ) + 1) / 2) / Gamma ((k : ℝ) / 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [chiMean_one, Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
      Gamma_one, mul_one, Gamma_one_half_eq, sqrt_div (by norm_num)]
  | succ k hk ih =>
    have hp : (0 : ℝ) < k := by exact_mod_cast hk
    have h1 := Gamma_pos_of_pos (show (0 : ℝ) < k / 2 by positivity)
    have h2 := Gamma_pos_of_pos (show (0 : ℝ) < ((k : ℝ) + 1) / 2 by positivity)
    apply mul_left_cancel₀ (chiMean_pos hk).ne'
    rw [chiMean_mul_succ hk, ih, Nat.cast_succ,
      show ((k : ℝ) + 1 + 1) / 2 = k / 2 + 1 by ring, Gamma_add_one (by positivity)]
    field_simp
    rw [sq_sqrt (by norm_num)]

theorem efficiency_one : efficiency 1 = 2 / π := by
  rw [efficiency, chiMean_one, sq_sqrt (by positivity), Nat.cast_one, div_one]

theorem efficiency_two : efficiency 2 = π / 4 := by
  have h : chiMean 1 * chiMean 2 = 1 := by simpa using chiMean_mul_succ (k := 1) (by decide)
  have h' := congrArg (fun x : ℝ => x ^ 2) h
  simp only [chiMean_one, mul_pow, sq_sqrt (by positivity : 0 ≤ 2 / π), one_pow] at h'
  rw [efficiency, Nat.cast_ofNat]
  field_simp at h' ⊢
  linarith

end WeightedMeans.Statistics.Estimation.EuclideanMean
