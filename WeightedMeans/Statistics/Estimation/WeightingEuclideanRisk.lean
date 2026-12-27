module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRiskStatement
import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import WeightedMeans.Foundations.Probability.ProductBlocks
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! # Squared error of independent Euclidean observations

The coordinate argument follows WeightingComplexRisk. Summing the
variances restores the joint squared length before applying the cap,
so the cost of a block average has no dimension factor.
-/

@[expose] public section

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory ProbabilityTheory Finset
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Score k}

theorem memLp_coordinate (hX : MemLp X 2 μ) (d : Fin k) :
    MemLp (fun z => X z d) 2 μ :=
  hX.of_le ((EuclideanSpace.proj d : Score k →L[ℝ] ℝ).continuous.measurable.comp_aemeasurable
    hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (.of_forall fun z => PiLp.norm_apply_le (X z) d)

theorem integral_coordinate (hX : Integrable X μ) (d : Fin k) :
    (∫ z, X z d ∂μ) = (∫ z, X z ∂μ) d :=
  (EuclideanSpace.proj d : Score k →L[ℝ] ℝ).integral_comp_comm hX

theorem coordinate_variance [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    ∑ d, Var[fun z => X z d; μ] =
      (∫ z, ‖X z‖ ^ 2 ∂μ) - ‖∫ z, X z ∂μ‖ ^ 2 := by
  have h (d : Fin k) : Var[fun z => X z d; μ] =
      (∫ z, X z d ^ 2 ∂μ) - (∫ z, X z ∂μ) d ^ 2 := by
    rw [variance_eq_sub (memLp_coordinate hX d), integral_coordinate (hX.integrable one_le_two)]
    rfl
  simp_rw [h, EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun d _ => (memLp_coordinate hX d).integrable_sq, sum_sub_distrib]

theorem mean_sq_le [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    ‖∫ z, X z ∂μ‖ ^ 2 ≤ ∫ z, ‖X z‖ ^ 2 ∂μ := by
  rw [← sub_nonneg, ← coordinate_variance hX]
  exact sum_nonneg fun _ _ => variance_nonneg _ _

variable {S : Type u} [Fintype S] {P : S → Measure (Score k)}
  [∀ l, IsProbabilityMeasure (P l)]

theorem integrable_sq_sum_mul_sub (h : ∀ l, MemLp (fun t => t) 2 (P l))
    (w : S → ℝ) (c : Score k) :
    Integrable (fun y => ‖∑ l, w l • y l - c‖ ^ 2) (Measure.pi P) := by
  have hs : MemLp (fun y : S → Score k => ∑ l, w l • y l) 2 (Measure.pi P) :=
    memLp_finsetSum _ fun l _ =>
      ((h l).comp_measurePreserving (measurePreserving_eval P l)).const_smul (w l)
  have hm := hs.sub (memLp_const c)
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

private theorem sum_coord (x : S → Score k) (d : Fin k) :
    (∑ l, x l) d = ∑ l, x l d :=
  map_sum (EuclideanSpace.proj d : Score k →L[ℝ] ℝ) x univ

/-- The squared bias plus a sum of within-slot variances, with each
variance computed from the joint squared length. -/
theorem integral_sq_sum_mul_sub (h : ∀ l, MemLp (fun t => t) 2 (P l))
    (w : S → ℝ) (c : Score k) :
    ∫ y, ‖∑ l, w l • y l - c‖ ^ 2 ∂Measure.pi P = ‖∑ l, w l • means k P l - c‖ ^ 2 +
      ∑ l, w l ^ 2 * ((∫ t, ‖t‖ ^ 2 ∂P l) - ‖means k P l‖ ^ 2) := by
  let F (d : Fin k) (l : S) (z : Score k) := (w l • z) d
  have mem (d : Fin k) (l : S) : MemLp (F d l) 2 (P l) :=
    memLp_coordinate ((h l).const_smul (w l)) d
  have int (d : Fin k) : Integrable
      (fun y => (∑ l, F d l (y l) - c d) ^ 2) (Measure.pi P) := by
    have hs : MemLp (fun y => ∑ l, F d l (y l)) 2 (Measure.pi P) :=
      memLp_finsetSum _ fun l _ => (mem d l).comp_measurePreserving (measurePreserving_eval P l)
    exact (hs.sub (memLp_const _)).integrable_sq
  have bias (d : Fin k) (l : S) : ∫ t, F d l t ∂P l = (w l • means k P l) d := by
    unfold F means
    refine (integral_coordinate (((h l).const_smul (w l)).integrable one_le_two) d).trans ?_
    simp only [Pi.smul_apply]
    rw [integral_smul (w l) (fun z : Score k => z)]
  have variance (l : S) :
      ∑ d, Var[F d l; P l] = w l ^ 2 * ((∫ t, ‖t‖ ^ 2 ∂P l) - ‖means k P l‖ ^ 2) := by
    refine (coordinate_variance ((h l).const_smul (w l))).trans ?_
    simp only [means, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      integral_const_mul, mul_sub]
    rw [integral_smul (w l) (fun z : Score k => z), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have diff (x y : Score k) :
      ‖x - y‖ ^ 2 = ∑ d, (x d - y d) ^ 2 := EuclideanSpace.real_norm_sq_eq _
  simp_rw [diff, sum_coord]
  change ∫ y, ∑ d, (∑ l, F d l (y l) - c d) ^ 2 ∂Measure.pi P = _
  rw [integral_finsetSum _ fun d _ => int d]
  have parts (d : Fin k) := integral_sq_sum_apply_sub (mem d) (c d)
  simp_rw [parts, bias, sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun l _ => variance l

/-- Integrability and exact risk are both consequences of joint second
moments and independence across observed slots. -/
theorem independentScoreRisk : IndependentScoreRisk.{u} :=
  fun h w c => ⟨integrable_sq_sum_mul_sub h w c, integral_sq_sum_mul_sub h w c⟩

/-- Independent point masses recover a fixed observation in every slot. -/
theorem outcomeError_dirac {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : Method k S) (x : ι → Score k) :
    outcomeError k p J b Q (fun i => Measure.dirac (x i)) =
      expectation p fun ω => ‖Q ω (fun l => x (J ω l)) - ∑ i, b ω i • x i‖ ^ 2 := by
  refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  simp only [pi_dirac_eq, means, integral_dirac]

end WeightedMeans.Statistics.Estimation.EuclideanMean
