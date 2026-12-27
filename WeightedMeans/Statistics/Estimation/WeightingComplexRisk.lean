module

public import WeightedMeans.Statistics.Estimation.WeightingComplexComponents
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Risk of a complex weighting under independent observations

The complex squared norm splits into the sum of the real and imaginary
squares. Real variance addition then applies without any restrictions on
the dependence between the real and imaginary parts within an observation.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open MeasureTheory ProbabilityTheory Finset

namespace ComplexDesign

variable {Ω S : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℂ}

theorem memLp_part (hX : MemLp X 2 μ) (d : Bool) :
    MemLp (fun z => complexPart (X z) d) 2 μ :=
  hX.of_le (((measurable_complexPart d).comp_aemeasurable
    hX.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
    (.of_forall fun x => abs_complexPart_le (X x) d)

theorem part_variance [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    ∑ d, Var[fun z => complexPart (X z) d; μ] =
      (∫ z, ‖X z‖ ^ 2 ∂μ) - ‖∫ z, X z ∂μ‖ ^ 2 := by
  have h (d : Bool) : Var[fun z => complexPart (X z) d; μ] =
      (∫ z, complexPart (X z) d ^ 2 ∂μ) - complexPart (∫ z, X z ∂μ) d ^ 2 := by
    rw [variance_eq_sub (memLp_part hX d), integral_complexPart (hX.integrable one_le_two)]
    rfl
  simp_rw [h, norm_sq_parts]
  rw [integral_finsetSum _ fun d _ => (memLp_part hX d).integrable_sq, sum_sub_distrib]

theorem mean_sq_le [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    ‖∫ z, X z ∂μ‖ ^ 2 ≤ ∫ z, ‖X z‖ ^ 2 ∂μ := by
  rw [← sub_nonneg, ← part_variance hX]
  exact sum_nonneg fun _ _ => variance_nonneg _ _

variable [Fintype S] {P : S → Measure ℂ} [∀ l, IsProbabilityMeasure (P l)]

/-- The exact risk is the squared bias plus a sum of squared-modulus weighted
variances. The population variables may have arbitrary complex laws. -/
theorem complex_risk (h : ∀ l, MemLp (fun t => t) 2 (P l)) (w : S → ℂ) (c : ℂ) :
    ∫ y, ‖∑ l, w l * y l - c‖ ^ 2 ∂Measure.pi P = ‖∑ l, w l * means P l - c‖ ^ 2 +
      ∑ l, ‖w l‖ ^ 2 * ((∫ t, ‖t‖ ^ 2 ∂P l) - ‖means P l‖ ^ 2) := by
  let F (d : Bool) (l : S) (z : ℂ) := complexPart (w l * z) d
  have mem (d : Bool) (l : S) : MemLp (F d l) 2 (P l) :=
    memLp_part ((h l).const_mul (w l)) d
  have int (d : Bool) : Integrable
      (fun y => (∑ l, F d l (y l) - complexPart c d) ^ 2) (Measure.pi P) := by
    have hs : MemLp (fun y => ∑ l, F d l (y l)) 2 (Measure.pi P) :=
      memLp_finsetSum _ fun l _ => (mem d l).comp_measurePreserving (measurePreserving_eval P l)
    exact (hs.sub (memLp_const _)).integrable_sq
  have bias (d : Bool) (l : S) :
      ∫ t, F d l t ∂P l = complexPart (w l * means P l) d := by
    unfold F means
    rw [integral_complexPart (((h l).const_mul (w l)).integrable one_le_two), integral_const_mul]
  have variance (l : S) :
      ∑ d, Var[F d l; P l] = ‖w l‖ ^ 2 * ((∫ t, ‖t‖ ^ 2 ∂P l) - ‖means P l‖ ^ 2) := by
    refine (part_variance ((h l).const_mul (w l))).trans ?_
    simp only [norm_mul, mul_pow, integral_const_mul, means, mul_sub]
    rw [integral_const_mul (w l) (fun z : ℂ => z), norm_mul, mul_pow]
  simp_rw [norm_sub_sq_eq, complexPart_sum]
  change ∫ y, ∑ d, (∑ l, F d l (y l) - complexPart c d) ^ 2 ∂Measure.pi P = _
  rw [integral_finsetSum _ fun d _ => int d]
  have parts (d : Bool) := integral_sq_sum_apply_sub (mem d) (complexPart c d)
  simp_rw [parts, bias, sum_add_distrib]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun l _ => variance l

end ComplexDesign

end WeightedMeans.Statistics.Estimation
