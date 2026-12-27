module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanEmpiricalFloor
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRisk

@[expose] public section

/-! # Simultaneous Euclidean weighting with independent outcomes

The scalar minimax problem uses the Gram matrix of the outcome means and
the vector of second moments. Correlation among the coordinates within a
single reading is unrestricted. The same weighting covers every dimension
and every law satisfying the second-moment bounds.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace Replication

variable {k : ℕ} {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- A single scalar covariance form upper bounds a draw's entire vector
loss, for arbitrary dependence among the coordinates of each reading. -/
theorem criterion_bounds {L : Type*} [Fintype L] (J : L → ι)
    (b : ι → ℝ) (w : L → ℝ) (P : ι → Measure (Score k)) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, MemLp (fun z => z) 2 (P i)) (d : ι → ℝ)
    (hd : ∀ i, (∫ z, ‖z‖ ^ 2 ∂P i) ≤ d i) :
    ∫ y, ‖∑ l, w l • y l - ∑ i, b i • means k P i‖ ^ 2 ∂Measure.pi (fun l => P (J l)) ≤
      criterion (gram (means k P), d) J b w := by
  rw [integral_sq_sum_mul_sub (P := fun l => P (J l)) (fun l => hP _)]
  simp only [criterion, gram_form, pooled_sum, gram_diag, means]
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun l _ => ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hd (J l)) le_rfl) (sq_nonneg _)

variable {Ω : Type u} {S : Ω → Type w} [Fintype Ω] [∀ ω, Fintype (S ω)]
  [DecidableEq (Σ ω, S ω)] {p : Ω → ℝ} {D : Set (ι → ℝ)}

theorem outcome_bound (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (W : Ω → (ι ⊕ Σ ω, S ω) → ℝ)
    {P : ι → Measure (Score k)} (hP : P ∈ outcomeLaws k D) :
    ∃ m ∈ momentsIn D, outcomeError k p J b
      (weighting k fun ω l => W ω (.inr ⟨ω, l⟩)) P ≤
      weightingForm p (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0) W
        (noisyCovariance (allSites J) m) := by
  obtain ⟨d, hd, h⟩ := hP
  have (i : ι) : IsProbabilityMeasure (P i) := (h i).1
  have mem (i : ι) : MemLp (fun z => z) 2 (P i) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (h i).2.1
  refine ⟨(gram (means k P), d), ⟨gram_psd _, hd, fun i => ?_⟩, ?_⟩
  · exact (gram_diag _ i).trans_le ((mean_sq_le (mem i)).trans (h i).2.2)
  · refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg ω)
    dsimp only
    rw [noisy_form]
    exact criterion_bounds _ _ _ P mem d (fun i => (h i).2.2)


end Replication

open Replication

/-- **A single weighting of independent outcomes for all dimensions.**
The competing method only has to meet its bound on finite laws supported
on spheres. -/
theorem simultaneousOutcomeComparison : SimultaneousOutcomeComparison.{u, v, w} := by
  classical
  intro Ω ι S _ _ _ p J b D hp cD kD hD
  obtain ⟨x, hx⟩ := hD
  have base : (vecMulVec x x, fun i => x i ^ 2) ∈ momentsIn D :=
    ⟨by simpa using posSemidef_vecMulVec_self_star x, hx, fun i => by simp [vecMulVec_apply, sq]⟩
  obtain ⟨W, _, ⟨m, hm, rfl⟩, bound⟩ := exists_weights_le_linearResidual hp.nonneg
    (S := noisyCovariance (allSites J) '' momentsIn D) ⟨_, _, base, rfl⟩
    ((convex_momentsIn cD).is_linear_image (isLinearMap_noisyCovariance (allSites J)))
    ((isCompact_momentsIn kD).image (continuous_noisyCovariance (allSites J)))
    (by rintro _ ⟨m, hm, rfl⟩; exact posSemidef_noisyCovariance _ hm)
    (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0)
  refine ⟨fun ω l => W ω (.inr ⟨ω, l⟩), fun k hk Q R hR P hP => ?_⟩
  obtain ⟨m', hm', h⟩ := outcome_bound hp J b W hP
  exact (mul_le_mul_of_nonneg_left (h.trans (bound _ ⟨m', hm', rfl⟩))
    (efficiency_pos hk).le).trans (outcome_floor hm hp J b hk Q R hR)

end WeightedMeans.Statistics.Estimation.EuclideanMean
