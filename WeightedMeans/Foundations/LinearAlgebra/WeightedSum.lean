module

public import WeightedMeans.Foundations.Probability.Vector
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-! # Finite weighted sums in a module

`weightedSum p v = ∑ i, p i • v i` is the weighted read of values `v` with
weights `p` (a convex combination when `p` is a probability vector), without
dependence on softmax or attention-head layers. -/

namespace WeightedMeans.Foundations.LinearAlgebra

open Finset
open WeightedMeans.Foundations.Probability (IsProbVec)

noncomputable section

variable {I E F : Type*} [Fintype I] {R : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]

/-- The read of values `v` with weights `p`: `∑ i, p i • v i`. -/
def weightedSum (p : I → R) (v : I → E) : E := ∑ i, p i • v i

theorem weightedSum_def (p : I → R) (v : I → E) : weightedSum p v = ∑ i, p i • v i := rfl

theorem weightedSum_apply {ι : Type*} (p : I → R) (v : I → ι → R) (j : ι) :
    weightedSum p v j = ∑ i, p i * v i j := by
  simp [weightedSum, Finset.sum_apply]

theorem weightedSum_add_right (p : I → R) (v w : I → E) :
    weightedSum p (v + w) = weightedSum p v + weightedSum p w := by
  simp [weightedSum, smul_add, sum_add_distrib]

theorem weightedSum_smul_left (c : R) (p : I → R) (v : I → E) :
    weightedSum (c • p) v = c • weightedSum p v := by
  simp [weightedSum, smul_sum, mul_smul]

theorem map_weightedSum (A : E →ₗ[R] F) (p : I → R) (v : I → E) :
    A (weightedSum p v) = weightedSum p (fun i => A (v i)) := by
  simp [weightedSum, map_sum]

theorem weightedSum_const {p : I → R} (mass : ∑ i, p i = 1) (c : E) :
    weightedSum p (fun _ => c) = c := by
  simp [weightedSum, ← sum_smul, mass]

end Semiring

section Ring

variable [Ring R] [AddCommGroup E] [Module R E]

theorem weightedSum_sub_right (p : I → R) (v w : I → E) :
    weightedSum p (v - w) = weightedSum p v - weightedSum p w := by
  simp [weightedSum, smul_sub, sum_sub_distrib]

theorem weightedSum_sub_left (p q : I → R) (v : I → E) :
    weightedSum p v - weightedSum q v = weightedSum (p - q) v := by
  simp [weightedSum, sub_smul, sum_sub_distrib]

theorem weightedSum_sub_const {p : I → R} (mass : ∑ i, p i = 1) (v : I → E) (c : E) :
    weightedSum p v - c = weightedSum p (fun i => v i - c) := by
  have h := weightedSum_sub_right p v (fun _ => c)
  rw [weightedSum_const mass] at h
  exact h.symm

end Ring

section Norm

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_weightedSum_le {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (v : I → E) :
    ‖weightedSum p v‖ ≤ ∑ i, p i * ‖v i‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hp i)]

theorem norm_weightedSum_le_of_le {p : I → ℝ} (hp : IsProbVec p)
    {v : I → E} {R : ℝ} (hv : ∀ i, ‖v i‖ ≤ R) : ‖weightedSum p v‖ ≤ R := by
  obtain ⟨hp, mass⟩ := hp
  refine (norm_weightedSum_le hp v).trans ?_
  calc ∑ i, p i * ‖v i‖ ≤ ∑ i, p i * R :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hp i)
    _ = R := by rw [← sum_mul, mass, one_mul]

end Norm

end

end WeightedMeans.Foundations.LinearAlgebra
