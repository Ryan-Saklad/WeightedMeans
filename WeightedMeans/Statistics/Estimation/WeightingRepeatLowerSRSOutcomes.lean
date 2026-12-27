module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSMoments
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import Mathlib.Tactic

@[expose] public section

/-! # Exact risk with independent repeated observations

For a fixed-size sample the error of the shrunken sample average is the sum of
squared bias, between-site sampling variance, and within-site outcome variance.
The first two terms involve only the observation means. The last term uses only
the average conditional variance.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {N m k : ℕ} {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {A : Ω → Finset (Fin N)}

/-- Split off the additional variance from independent readings. -/
theorem outcome_decomposition (mom : RepeatSamplingMoments p A m) (hm0 : 0 < m) (hk : 0 < k)
    {P : Fin N → Measure ℝ} (hP : ∀ i, IsProbabilityMeasure (P i))
    (h2 : ∀ i, Integrable (fun t => t ^ 2) (P i)) (c : ℝ) :
    outcomeError p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N))
      (weighting (S := fun ω => ↥(A ω) × Fin k) fun _ _ => c / ((m : ℝ) * k)) P =
      samplingError p A (fun _ => uniformVec (Fin N)) (weighting fun _ _ => c / m)
        (fun i => ∫ t, t ∂P i) +
      c ^ 2 * (1 / ((m : ℝ) * k)) * expectation (uniformVec _)
        (fun i => (∫ t, t ^ 2 ∂P i) - (∫ t, t ∂P i) ^ 2) := by
  let x (i) := ∫ t, t ∂P i
  let v (i) := (∫ t, t ^ 2 ∂P i) - x i ^ 2
  have mem (i) : MemLp (fun t => t) 2 (P i) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (h2 i)
  have first (ω) : (∑ l : ↥(A ω) × Fin k, (c / ((m : ℝ) * k)) * x l.1) =
      ∑ i : ↥(A ω), c / m * x i := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have second (ω) : (∑ l : ↥(A ω) × Fin k, (c / ((m : ℝ) * k)) ^ 2 * v l.1) =
      c ^ 2 * (1 / ((m : ℝ) * k)) * ∑ i : ↥(A ω), 1 / (m : ℝ) * v i := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have cond (ω) :
      (∫ y : ↥(A ω) × Fin k → ℝ,
          (∑ l, c / ((m : ℝ) * k) * y l - expectation (uniformVec _) x) ^ 2
            ∂Measure.pi (fun l : ↥(A ω) × Fin k => P l.1)) =
      (∑ i : ↥(A ω), c / m * x i - expectation (uniformVec _) x) ^ 2 +
      c ^ 2 * (1 / ((m : ℝ) * k)) * ∑ i : ↥(A ω), 1 / (m : ℝ) * v i := by
    rw [integral_sq_sum_mul_sub (P := fun l : ↥(A ω) × Fin k => P l.1)
      (fun l => mem l.1) (fun _ => c / ((m : ℝ) * k))]
    exact congrArg₂ (· + ·) (congrArg (fun a => (a - expectation (uniformVec _) x) ^ 2)
      (first ω)) (second ω)
  unfold outcomeError weighting samplingError
  refine (congrArg (expectation p) (funext cond)).trans ?_
  rw [expectation_add, expectation_const_mul, (mom.2 v).1]
  rfl

theorem between_within {P : Fin N → Measure ℝ} (hN : 1 < N)
    (hP : ∀ i, IsProbabilityMeasure (P i))
    (h2 : ∀ i, Integrable (fun t => t ^ 2) (P i)) (h1 : ∀ i, (∫ t, t ^ 2 ∂P i) ≤ 1) :
    let x := fun i => ∫ t, t ∂P i
    let V := expectation (uniformVec _) (fun i => x i ^ 2) - expectation (uniformVec _) x ^ 2
    let W := expectation (uniformVec _) (fun i => (∫ t, t ^ 2 ∂P i) - x i ^ 2)
    0 ≤ V ∧ 0 ≤ W ∧ V + W + expectation (uniformVec _) x ^ 2 ≤ 1 := by
  have : NeZero N := ⟨by omega⟩
  have norm : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  dsimp only
  constructor
  · rw [← variance_eq_sub norm.sum_eq_one]
    exact variance_nonneg norm.nonneg _
  constructor
  · apply expectation_nonneg norm.nonneg
    intro i
    have mem : MemLp (fun t => t) 2 (P i) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr (h2 i)
    have := (ProbabilityTheory.variance_eq_sub mem).symm.trans_ge
      (ProbabilityTheory.variance_nonneg _ _)
    exact this
  · rw [expectation_sub]
    have le := expectation_mono (f := fun i => ∫ t, t ^ 2 ∂P i) (g := fun _ => 1)
      norm.nonneg h1
    rw [expectation_const_of_sum norm.sum_eq_one] at le
    linarith only [le]

end RepeatLower

end WeightedMeans.Statistics.Estimation
