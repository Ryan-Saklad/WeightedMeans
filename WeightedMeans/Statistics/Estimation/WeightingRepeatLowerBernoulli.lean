module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerScore
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section

/-! # The sharp Bernoulli lower bound with a random number of readings

This is the classical result of Herman Rubin, credited by Wald (1950), p. 142 n. 11, and
Hodges and Lehmann (1950). Our proof follows the differential-inequality approach of
Hodges and Lehmann (1951), Some applications of the Cramér–Rao inequality, §2, Problem 5,
equation (2.10). A strict improvement over the equalizer is ruled out at the first crossing.
We allow any finite ancillary draw, even one which changes the number of observations.
A linear correction to the excess response cancels the quadratic dependence of the
reference risk on the mean. This gives the same bound as the symmetric beta prior of
total concentration `s`, simultaneously for all values of the sample size.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Choice (boolSign)
open scoped ENNReal

open Filter Topology

namespace RepeatLower

/-- The signed directional term from the score comparison is nonnegative somewhere. -/
theorem exists_nonnegative_score {s : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, ∀ d, HasDerivAt g d x →
      0 ≤ (1 - x ^ 2) * d - s * x * g x := by
  by_cases left : 0 ≤ g (-1)
  · exact ⟨-1, by norm_num, fun d _ => by
      nlinarith only [mul_nonneg hs left]⟩
  by_cases right : g 1 ≤ 0
  · exact ⟨1, by norm_num, fun d _ => by
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs right]⟩
  have lower := lt_of_not_ge left
  have upper := lt_of_not_ge right
  let roots := Set.Icc (-1 : ℝ) 1 ∩ {x | g x = 0}
  have nonempty : roots.Nonempty := by
    obtain ⟨x, hx, eq⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      hg.continuousOn (show (0 : ℝ) ∈ Set.Icc (g (-1)) (g 1) from ⟨lower.le, upper.le⟩)
    exact ⟨x, hx, eq⟩
  have compact : IsCompact roots := isCompact_Icc.inter_right (isClosed_eq hg continuous_const)
  obtain ⟨x, ⟨hx, hz⟩, least⟩ := compact.exists_isLeast nonempty
  change g x = 0 at hz
  have hx' : -1 < x := hx.1.lt_of_ne fun eq => left (by rw [eq, hz])
  refine ⟨x, hx, fun d hd => ?_⟩
  have nonneg : 0 ≤ d := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx')]
      with y (hy : y < x) (hy' : -1 < y)
    rw [slope_comm]
    refine (slope_nonneg_iff_of_le hy.le).mpr ?_
    rw [hz]
    by_contra! pos
    obtain ⟨z, hzy, eq⟩ := intermediate_value_Icc hy'.le hg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (g (-1)) (g y) from ⟨lower.le, pos.le⟩)
    have hzr : z ∈ roots := ⟨⟨hzy.1, hzy.2.trans (hy.le.trans hx.2)⟩, eq⟩
    exact (not_lt.mpr (least hzr)) (hzy.2.trans_lt hy)
  rw [hz, mul_zero, sub_zero]
  exact mul_nonneg (by nlinarith [hx.1, hx.2]) nonneg

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The excess response over the scaled sample sum, with the common denominator removed. -/
def excess (n s : ℝ) (Q : (S → Bool) → ℝ) (z : S → Bool) : ℝ :=
  (n + s) * Q z - total z

/-- Expand the squared loss about the classical equalizer. -/
theorem response_floor {n : ℝ} (s : ℝ) (card : (Fintype.card S : ℝ) = n) (Q : (S → Bool) → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ d, HasDerivAt (response (excess n s Q)) d x ∧
      n * (1 - x ^ 2) + (s * x) ^ 2 + 2 * ((1 - x ^ 2) * d - s * x * response (excess n s Q) x) ≤
        (n + s) ^ 2 * response (fun z => (Q z - x) ^ 2) x := by
  let F := excess n s Q
  let D := n + s
  obtain ⟨d, hd, score⟩ := response_derivative F x
  refine ⟨d, hd, ?_⟩
  have base : response (fun z : S → Bool => (total z - D * x) ^ 2) x = n * (1 - x ^ 2) + (s * x) ^ 2 := by
    have expand (z : S → Bool) : (total z - D * x) ^ 2 =
        total z * total z - (2 * D * x) * total z + (D * x) ^ 2 := by ring
    simp only [response, expand, expectation_add, expectation_sub, expectation_const_mul,
      expectation_const_of_sum (mass_normalized x)]
    have second := total_second (S := S) x
    have first := total_mean (S := S) x
    unfold response at second first
    rw [second, first, card]
    unfold D
    ring
  have mixed : response (fun z => (total z - D * x) * F z) x =
      (1 - x ^ 2) * d - s * x * response F x := by
    have expand (z) : (total z - D * x) * F z = total z * F z - D * x * F z := by ring
    rw [score, card]
    simp only [response, expand, expectation_sub, expectation_const_mul]
    unfold D
    ring
  have compare : response (fun z => (total z - D * x) ^ 2 + 2 * ((total z - D * x) * F z)) x ≤
      response (fun z => D ^ 2 * (Q z - x) ^ 2) x := by
    refine expectation_mono (mass_isProbVec hx).nonneg fun z => ?_
    have eq : F z = D * Q z - total z := rfl
    rw [eq]
    linarith only [sq_nonneg (D * Q z - total z)]
  unfold response at base mixed compare
  rw [expectation_add, expectation_const_mul, expectation_const_mul, base, mixed] at compare
  exact compare

/-- The correction accounts for the difference between the sign count and `s²`. -/
def corrected (n s : ℝ) (Q : (S → Bool) → ℝ) (x : ℝ) : ℝ :=
  (response (excess n s Q) x + ((n - s ^ 2) / (2 * (1 + s))) * x) / (n + s) ^ 2

theorem corrected_continuous (n s : ℝ) (Q : (S → Bool) → ℝ) :
    Continuous (corrected n s Q) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨d, hd, _⟩ := response_derivative (excess n s Q) x
  exact ((hd.add ((hasDerivAt_id' x).const_mul _)).div_const _).continuousAt

theorem corrected_floor {n s : ℝ} (hs : 0 < s) (card : (Fintype.card S : ℝ) = n)
    (Q : (S → Bool) → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ d, HasDerivAt (corrected n s Q) d x ∧
      s / ((1 + s) * (n + s)) + 2 * ((1 - x ^ 2) * d - s * x * corrected n s Q x) ≤
        response (fun z => (Q z - x) ^ 2) x := by
  obtain ⟨d, hd, lower⟩ := response_floor s card Q hx
  have hn : 0 ≤ n := card ▸ Nat.cast_nonneg _
  have hd' := ((hd.add ((hasDerivAt_id' x).const_mul ((n - s ^ 2) / (2 * (1 + s))))).div_const
    ((n + s) ^ 2))
  refine ⟨_, hd', ?_⟩
  apply le_trans _ ((div_le_iff₀' (by positivity : 0 < (n + s) ^ 2)).mpr lower)
  apply le_of_eq
  unfold corrected
  field_simp
  ring

end RepeatLower

end WeightedMeans.Statistics.Estimation
