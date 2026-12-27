module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanFloor

@[expose] public section

/-! # A scalar weighting for all Euclidean dimensions

The minimax theorem and Gaussian regression use the same scalar covariance
relaxation. In particular the weights are fixed before the dimension of the
observations or even the competing method is supplied.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

/-- **One weighting for every dimension.** -/
theorem simultaneousComparison : SimultaneousComparison.{u, v} := by
  intro Ω ι _ _ p A b D hp cD kD hD
  obtain ⟨x₀, hx₀⟩ := hD
  obtain ⟨W, M, hM, bound⟩ := exists_weights_le_linearResidual hp.nonneg
    ⟨_, vecMulVec_mem_covariancesIn hx₀⟩ (convex_covariancesIn cD) (isCompact_covariancesIn kD)
    (fun M hM => hM.1) A b
  refine ⟨fun ω j => W ω j, fun k hk Q R hR x hx => ?_⟩
  rw [error_weighting]
  refine (mul_le_mul_of_nonneg_left (bound _ (gram_mem hx)) (efficiency_pos hk).le).trans ?_
  refine fixedCovarianceBound p A b hp M hM.1 k hk Q R fun y hy => hR y ?_
  have eq : (fun i => ‖y i‖ ^ 2) = M.diag := funext hy
  exact show (fun i => ‖y i‖ ^ 2) ∈ D from eq.symm ▸ hM.2

/-- In the unit-ball model, any bound valid throughout the ball for an
arbitrary method controls one common weighting. -/
theorem exists_weights_of_unit_ball {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    {p : Ω → ℝ} (hp : IsProbVec p) (A : Ω → Finset ι) (b : Ω → ι → ℝ) :
    ∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ k : ℕ, 0 < k →
      ∀ (Q : Method k fun ω => ↥(A ω)) (R : ℝ),
        (∀ x : ι → Score k, (∀ i, ‖x i‖ ≤ 1) → error k p A b Q x ≤ R) →
        ∀ x : ι → Score k, (∀ i, ‖x i‖ ≤ 1) →
          efficiency k * error k p A b (weighting k w) x ≤ R := by
  let D : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc 0 1
  have mem (k : ℕ) (x : ι → Score k) : x ∈ feasible k D ↔ ∀ i, ‖x i‖ ≤ 1 := by
    simp only [D, feasible, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, sq_nonneg, true_and]
    exact forall_congr' fun i => by simp
  have ne : (squaresIn D).Nonempty := ⟨0, by
    intro i _
    simp⟩
  obtain ⟨w, hw⟩ := simultaneousComparison p A b D hp (convex_pi fun _ _ => convex_Icc 0 1)
    (isCompact_univ_pi fun _ => isCompact_Icc) ne
  exact ⟨w, fun k hk Q R hR x hx =>
    hw k hk Q R (fun y hy => hR y ((mem k y).mp hy)) x ((mem k x).mpr hx)⟩

end WeightedMeans.Statistics.Estimation.EuclideanMean
