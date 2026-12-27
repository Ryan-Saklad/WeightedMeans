module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanUpperStatement
public import WeightedMeans.Statistics.Estimation.WeightingIsEnough

@[expose] public section

/-! # The Gram matrix of a vector population

The scalar covariance minimax problem is common to all dimensions. A
population in any one dimension supplies a positive semidefinite matrix in
the same feasible set.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

variable {k : ℕ} {ι : Type*} [Fintype ι]

/-- The Gram matrix as the sum of the coordinate outer products. -/
def gram (x : ι → Score k) : Matrix ι ι ℝ :=
  ∑ t, vecMulVec (fun i => x i t) (fun i => x i t)

omit [Fintype ι] in
theorem gram_psd (x : ι → Score k) : (gram x).PosSemidef := by
  refine posSemidef_sum _ fun t _ => ?_
  simpa using posSemidef_vecMulVec_self_star (fun i => x i t)

omit [Fintype ι] in
theorem gram_diag (x : ι → Score k) (i : ι) : gram x i i = ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [gram, Matrix.sum_apply, vecMulVec_apply, sq]

omit [Fintype ι] in
theorem gram_mem {D : Set (ι → ℝ)} {x : ι → Score k} (hx : x ∈ feasible k D) :
    gram x ∈ covariancesIn D := by
  have h : (gram x).diag = fun i => ‖x i‖ ^ 2 := funext (gram_diag x)
  exact ⟨gram_psd x, h.symm ▸ (show (fun i => ‖x i‖ ^ 2) ∈ D from hx)⟩

theorem coord_sum {α : Type*} [Fintype α] (x : α → Score k) (t : Fin k) :
    (∑ i, x i) t = ∑ i, x i t := by
  exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) t) x Finset.univ

theorem gram_form (v : ι → ℝ) (x : ι → Score k) :
    v ⬝ᵥ gram x *ᵥ v = ‖∑ i, v i • x i‖ ^ 2 := by
  rw [gram, Matrix.sum_mulVec, dotProduct_sum, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm (fun i => x i t), coord_sum]
  simp [sq, dotProduct]

theorem indicator_smul_sum (A : Finset ι) (W : ι → ℝ) (x : ι → Score k) :
    ∑ i, (A : Set ι).indicator W i • x i = ∑ j : A, W j • x j := by
  classical
  rw [Finset.sum_coe_sort A (fun j => W j • x j)]
  simp [Set.indicator_apply, ite_smul, Finset.sum_ite_mem]

theorem error_weighting {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset ι)
    (b W : Ω → ι → ℝ) (x : ι → Score k) :
    error k p A b (weighting k fun ω (j : A ω) => W ω j) x =
      weightingForm p A b W (gram x) := by
  refine Finset.sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  dsimp only
  rw [gram_form]
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, indicator_smul_sum, weighting]

end WeightedMeans.Statistics.Estimation.EuclideanMean
