module

public import WeightedMeans.Foundations.Probability.NormalVector
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanNet
public import WeightedMeans.Statistics.Estimation.WeightingFloor
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Gaussian rows and least squares

The covariance is the Kronecker product of the population covariance and
an identity. A single coordinate of a least-squares residual is independent
of the entire observed subarray, even at a singular population covariance.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace GaussianRows

open scoped Kronecker NNReal

/-- One scalar per unit and coordinate. -/
abbrev Table (ι : Type*) (k : ℕ) := ι × Fin k → ℝ

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {M : Matrix ι ι ℝ}

/-- Independent columns of Gaussian unit values. -/
abbrev law (M : Matrix ι ι ℝ) (k : ℕ) : Measure (Table ι k) :=
  normalVector 0 (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))

theorem joint (M : Matrix ι ι ℝ) (k : ℕ) : HasGaussianLaw id (law M k) := by
  have : IsGaussian (law M k) :=
    (hasGaussianLaw_coordinates (M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ))).isGaussian_map
  exact IsGaussian.hasGaussianLaw_id

theorem mem (M : Matrix ι ι ℝ) (i : ι) (t : Fin k) :
    MemLp (fun g => g (i, t)) 2 (law M k) :=
  ((joint M k).eval (i, t)).memLp_two

theorem centered (M : Matrix ι ι ℝ) (i : ι) (t : Fin k) :
    ∫ g, g (i, t) ∂law M k = 0 := integral_eval_normalVector _ _ _

theorem covariance (hM : M.PosSemidef) (i j : ι) (s t : Fin k) :
    cov[fun g => g (i, s), fun g => g (j, t); law M k] =
      M i j * (if s = t then 1 else 0) := by
  rw [(hasCovarianceMatrix_normalVector 0 (hM.kronecker PosSemidef.one)).covariance_eq]
  simp [Matrix.one_apply]

/-- A standardized nondegenerate row has the Euclidean standard normal law. -/
theorem standard (hM : M.PosSemidef) (k : ℕ) {i : ι} (hi : 0 < M i i) :
    (law M k).map (fun g => (WithLp.toLp 2 fun t => g (i, t) / √(M i i) : Score k)) =
      stdGaussian (Score k) := by
  let A : Matrix (Fin k) (ι × Fin k) ℝ :=
    Matrix.of fun t z => if z = (i, t) then (√(M i i))⁻¹ else 0
  let C := M ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℝ)
  have hA : (fun g : Table ι k => fun t => g (i, t) / √(M i i)) =
      fun g => (0 : Fin k → ℝ) + A *ᵥ g := by
    ext g t
    simp [A, mulVec, dotProduct, div_eq_mul_inv, mul_comm]
  have hC : A * C * Aᵀ = diagonal (fun _ : Fin k => ((1 : ℝ≥0) : ℝ)) := by
    ext s t
    simp only [A, C, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.kronecker_apply, Matrix.one_apply, diagonal_apply, mul_ite, ite_mul, zero_mul,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, NNReal.coe_one]
    split
    · have : 0 < √(M i i) := by positivity
      field_simp
      rw [sq_sqrt hi.le]
    · ring
  have first : (law M k).map (fun g => fun t => g (i, t) / √(M i i)) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
    rw [hA, law, normalVector_map_affine _ (hM.kronecker PosSemidef.one), hC, mulVec_zero,
      add_zero, normalVector_diagonal]
    rfl
  rw [← map_pi_eq_stdGaussian, ← first, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- A fixed linear combination of the entries of one column. -/
def combination (v : ι → ℝ) (t : Fin k) (g : Table ι k) : ℝ :=
  ∑ i, v i * g (i, t)

theorem mem_combination (M : Matrix ι ι ℝ) (v : ι → ℝ) (t : Fin k) :
    MemLp (combination v t) 2 (law M k) :=
  memLp_finsetSum _ fun i _ => (mem M i t).const_mul (v i)

theorem variance (hM : M.PosSemidef) (v : ι → ℝ) (t : Fin k) :
    ∫ g, combination v t g ^ 2 ∂law M k = v ⬝ᵥ M *ᵥ v := by
  exact integral_sum_mul_sq (fun i => mem M i t) (fun i => centered M i t)
    (fun i j => by simpa using covariance hM i j t t) v

theorem covariance_combination (hM : M.PosSemidef) (i : ι) (v : ι → ℝ) (s t : Fin k) :
    cov[fun g => g (i, s), combination v t; law M k] =
      (M *ᵥ v) i * (if s = t then 1 else 0) := by
  unfold combination
  rw [covariance_fun_sum_right (fun j => (mem M j t).const_mul (v j)) (mem M i s)]
  simp only [covariance_const_mul_right, covariance hM, mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end GaussianRows

end WeightedMeans.Statistics.Estimation.EuclideanMean
