module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerBayesStatement
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerBernoulli
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import Mathlib.Tactic

@[expose] public section

/-! # A common-mean lower bound with ancillary sample sizes

The classical Bernoulli argument is due to Rubin (Wald 1950, p. 142 n. 11) and
Hodges and Lehmann (1950, 1951, 1982). We use the polynomial score comparison across
the entire design, so the same signed mean works for the mixture.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal


namespace RepeatLower

theorem simultaneous {Ω : Type*} {S : Ω → Type*} [Fintype Ω] [∀ ω, Fintype (S ω)]
    [∀ ω, DecidableEq (S ω)] {p : Ω → ℝ} (hp : IsProbVec p) {s : ℝ} (hs : 0 < s)
    (Q : (ω : Ω) → (S ω → Bool) → ℝ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, expectation p (fun ω => s / ((1 + s) * (Fintype.card (S ω) + s))) ≤
      expectation p fun ω => response (fun z => (Q ω z - x) ^ 2) x := by
  let n (ω : Ω) : ℝ := Fintype.card (S ω)
  let g (t : ℝ) := expectation p fun ω => corrected (n ω) s (Q ω) t
  have hg : Continuous g := by
    exact continuous_finsetSum _ fun ω _ => continuous_const.mul (corrected_continuous _ _ _)
  obtain ⟨x, hx, bound⟩ := exists_nonnegative_score hs.le hg
  refine ⟨x, hx, ?_⟩
  choose d hd rate using fun ω => corrected_floor hs (n := n ω) rfl (Q ω) hx
  have all : HasDerivAt g (expectation p d) x := by
    have each (ω : Ω) (_ : ω ∈ univ) :
        HasDerivAt (fun t => p ω * corrected (n ω) s (Q ω) t) (p ω * d ω) x :=
      (hd ω).const_mul _
    exact HasDerivAt.fun_sum each
  have compare := expectation_mono hp.nonneg rate
  rw [expectation_add, expectation_const_mul, expectation_sub, expectation_const_mul,
    expectation_const_mul] at compare
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (bound _ all))).trans compare

theorem signed_mean {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ P {1, -1} = 1 ∧ P.real {1} = (1 + x) / 2 := by
  let a := (1 + x) / 2
  have ha : 0 ≤ a := by unfold a; linarith [hx.1]
  have hb : 0 ≤ 1 - a := by unfold a; linarith [hx.2]
  have norm : ENNReal.ofReal a + ENNReal.ofReal (1 - a) = 1 := by
    rw [← ENNReal.ofReal_add ha hb, add_sub_cancel, ENNReal.ofReal_one]
  refine ⟨ENNReal.ofReal a • Measure.dirac 1 + ENNReal.ofReal (1 - a) • Measure.dirac (-1),
    ⟨?_⟩, ?_, ?_⟩
  · simpa using norm
  · simpa [Measure.dirac_apply, Set.indicator] using norm
  · rw [measureReal_def]
    change _ = a
    simp [Set.indicator, show (-1 : ℝ) ≠ 1 by norm_num, ENNReal.toReal_ofReal ha]

end RepeatLower

theorem weightingRepeatLowerBayes : WeightingRepeatLowerBayes := by
  classical
  intro Ω ι S _ _ _ p J b hp hb s hs Q
  obtain ⟨x, hx, lower⟩ := RepeatLower.simultaneous (S := S) hp hs
    (fun ω z => Q ω (fun l => boolSign (z l)))
  obtain ⟨P, hP, support, pos⟩ := RepeatLower.signed_mean hx
  refine ⟨P, hP, support, ?_⟩
  rw [outcomeError_of_signs p J b Q (fun _ => ⟨hP, support⟩)]
  simp only [pos, show 2 * ((1 + x) / 2) - 1 = x by ring, ← sum_mul, hb, one_mul]
  exact lower

theorem weightingRepeatLowerFixed : WeightingRepeatLowerFixed := by
  intro Ω ι S _ _ _ p J b hp hb n hn hn' Q
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨P, hP, support, lower⟩ := weightingRepeatLowerBayes p J b hp hb _ hs Q
  refine ⟨P, hP, support, le_trans (le_of_eq ?_) lower⟩
  simp only [hn', expectation_const_of_sum hp.sum_eq_one]
  generalize h : Real.sqrt n = s at *
  have eq : (n : ℝ) = s ^ 2 := by rw [← h, Real.sq_sqrt (by positivity)]
  rw [eq]
  field_simp
  ring

end WeightedMeans.Statistics.Estimation
