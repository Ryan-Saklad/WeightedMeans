module

public import WeightedMeans.Statistics.Estimation.WeightingAffineSharpStatement
public import WeightedMeans.Statistics.Estimation.WeightingSharp
import Mathlib.Tactic

@[expose] public section

/-! # Affine sharpness on a single mean

For any fixed intercept and weights, average the errors at a sign vector
and its negative. The cross term disappears. Thus one orientation has
error at least that of the unshifted weighting. The difficult population
and the competing method come from `WeightingSharp`.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

noncomputable section

variable {Ω ι : Type*} {S : Ω → Type*} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]

/-- Scalar specialization of vector risk with one target coordinate. -/
theorem vectorSamplingError_unitMean (p : Ω → ℝ) (A : Ω → Finset ι)
    (Q : VectorMethod (fun ω => ↥(A ω)) Unit) (x : ι → ℝ) :
    vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1) Q x =
      samplingError p A (fun _ => uniformVec ι) (fun ω y => Q ω y ()) x := by
  rw [vectorSamplingError, samplingError]
  apply congrArg (expectation p)
  funext ω
  simp only [one_mulVec, dotProduct, Fintype.sum_unique, sq]
  rfl

/-- The one-coordinate outcome loss is the scalar outcome error. -/
theorem vectorOutcomeError_unitMean (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (Q : VectorMethod S Unit) (P : ι → Measure ℝ) :
    vectorOutcomeError p J (fun _ => unitMeanTarget ι) (fun _ => 1) Q P =
      outcomeError p J (fun _ => uniformVec ι) (fun ω y => Q ω y ()) P := by
  rw [vectorOutcomeError, outcomeError]
  apply congrArg (expectation p)
  funext ω
  apply integral_congr_ae
  filter_upwards with y
  simp only [one_mulVec, dotProduct, Fintype.sum_unique, sq]
  rfl

/-- One of two opposite inputs forces every affine rule to pay at least
the linear loss. This compares the same matrix of weights on both sides. -/
theorem exists_affine_error_ge_at_sign {p : Ω → ℝ} (hp : IsProbVec p)
    (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (w : (ω : Ω) → S ω → ℝ)
    (a : Ω → ℝ) (x : ι → ℝ) :
    ∃ z : ι → ℝ, (z = x ∨ z = -x) ∧
      outcomeError p J b (weighting w) (fun i => Measure.dirac (x i)) ≤
      outcomeError p J b (fun ω y => a ω + weighting w ω y) (fun i => Measure.dirac (z i)) := by
  let Q : Method S := fun ω y => a ω + weighting w ω y
  let risk (z : ι → ℝ) := outcomeError p J b Q (fun i => Measure.dirac (z i))
  let R := outcomeError p J b (weighting w) (fun i => Measure.dirac (x i))
  have both : R + R ≤ risk x + risk (-x) := by
    dsimp only [R, risk, Q]
    simp only [outcomeError_dirac, expectation, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg ω)
    simp only [weighting, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    linarith only [sq_nonneg (a ω)]
  by_cases h : R ≤ risk x
  · exact ⟨x, Or.inl rfl, h⟩
  · exact ⟨-x, Or.inr rfl, show R ≤ risk (-x) by linarith only [both, h]⟩

/-- At a single mean the extra intercept cannot improve the universal constant. -/
theorem affineWeightingHalfPiIsSharp : AffineWeightingHalfPiIsSharp := by
  intro c hc
  obtain ⟨Ω, ι, _, _, p, A, Q, hp, hQ⟩ := weightingHalfPiIsSharp c hc
  refine ⟨Ω, ι, inferInstance, inferInstance, p, A, fun ω y _ => Q ω y, hp, fun a W => ?_⟩
  let w (ω) := W ω ()
  obtain ⟨x, hx, gap⟩ := hQ w
  obtain ⟨z, hz, bound⟩ := exists_affine_error_ge_at_sign (S := fun ω => ↥(A ω)) hp
    (fun _ i => (i : ι)) (fun _ => uniformVec ι) w (fun ω => a ω ()) x
  rw [outcomeError_dirac, outcomeError_dirac] at bound
  refine ⟨z, fun i => ?_, fun y hy => ?_⟩
  · rcases hz with rfl | rfl <;> simpa only [Pi.neg_apply, abs_neg] using hx i
  · rw [vectorSamplingError_unitMean, vectorSamplingError_unitMean]
    exact (gap y hy).trans_le bound

/-- Every positive repetition count has the same obstruction, even for point
masses on the affine side and all bounded laws on the competing side. -/
theorem affineWeightingHalfPiIsSharpOutcomes : AffineWeightingHalfPiIsSharpOutcomes := by
  intro c hc
  obtain ⟨r, m, E, hr, hE⟩ := exists_outcomeError_lt (max_lt hc (by positivity : 0 < π / 2))
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let Ω := Fin r × (Fin m → Fin r → Bool)
  let ι := Fin r → Bool
  refine ⟨Ω, ι, inferInstance, inferInstance, uniformVec Ω, seenHalf, isProbVec_uniformVec,
    fun k hk => ?_⟩
  obtain ⟨Q, small, large⟩ := hE k hk
  refine ⟨fun ω y _ => Q ω y, fun a W => ?_⟩
  let w (ω) := W ω ()
  obtain ⟨x, hx, gap⟩ := large w
  obtain ⟨z, hz, bound⟩ := exists_affine_error_ge_at_sign
    (S := fun ω : Ω => ↥(seenHalf ω) × Fin k) isProbVec_uniformVec
    (fun _ j => (j.1 : ι)) (fun _ => uniformVec ι) w (fun ω => a ω ()) x
  refine ⟨z, fun i => ?_, fun P hP => ?_⟩
  · rcases hz with rfl | rfl <;> simpa only [Pi.neg_apply, abs_neg] using hx i
  · rw [vectorOutcomeError_unitMean, vectorOutcomeError_unitMean]
    refine lt_of_le_of_lt ?_ (gap.trans_le bound)
    apply le_trans _ (mul_le_mul_of_nonneg_left (small P hP) (le_max_right _ _))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (expectation_nonneg isProbVec_uniformVec.nonneg fun _ =>
        integral_nonneg fun _ => sq_nonneg _)

end

end WeightedMeans.Statistics.Estimation
