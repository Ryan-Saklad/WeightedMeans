module

public import WeightedMeans.Statistics.Estimation.WeightingBlocks
public import WeightedMeans.Statistics.Estimation.WeightingAffineSharp
import Mathlib.Tactic

@[expose] public section

/-! # Sharpness with only second moments bounded

Use the Lipschitz competing method from the bounded example on empirical
block means. Enlarging the blocks makes the extra cost as small as needed.
On constant sign inputs within each block, all weights on that block collapse
to a single coefficient. Opposite signs remove any advantage of an intercept.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal

noncomputable section

private theorem average_contract {I T : Type*} [Fintype I] [Fintype T] (f : I → T)
    (x y : T → ℝ) :
    |expectation (uniformVec I) (fun i => x (f i)) -
      expectation (uniformVec I) (fun i => y (f i))| ≤ ‖x - y‖ := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [expectation]
  | inr h =>
    have prob : IsProbVec (uniformVec I) := isProbVec_uniformVec
    rw [← expectation_sub]
    unfold expectation
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, uniformVec I i * ‖x - y‖ := by
        refine sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (prob.nonneg i)]
        apply mul_le_mul_of_nonneg_left _ (prob.nonneg i)
        exact norm_le_pi_norm (x - y) (f i)
      _ = _ := by rw [← sum_mul, prob.sum_eq_one, one_mul]

private theorem splitThreshold (t u v : ℝ) :
    u + towardsZero t ((v - u) / 2) =
      max (v / 2 - t) (u / 2) + min (v / 2 + t) (u / 2) := by
  unfold towardsZero
  calc
    _ = (u / 2 + max ((v - u) / 2 - t) 0) + (u / 2 + min ((v - u) / 2 + t) 0) := by ring
    _ = _ := by
      rw [← max_add_add_left, ← min_add_add_left, add_zero,
        show u / 2 + ((v - u) / 2 - t) = v / 2 - t by ring,
        show u / 2 + ((v - u) / 2 + t) = v / 2 + t by ring]

/-- Uniform Lipschitz bound for the half-sample method. Repeated selections
in the second average do not change the sup-norm estimate. -/
theorem lipschitzWith_halfMethod {r m : ℕ} (t : ℝ)
    (ω : Fin r × (Fin m → Fin r → Bool)) : LipschitzWith 1 (halfMethod t ω) := by
  let lo (u : Fin r → Bool) : seenHalf ω :=
    ⟨Function.update u ω.1 false, update_false_mem_seenHalf ω u⟩
  let hi (j : Fin m) : seenHalf ω :=
    ⟨Function.update (ω.2 j) ω.1 true, update_true_mem_seenHalf ω j⟩
  let low (y : ↥(seenHalf ω) → ℝ) := expectation (uniformVec (Fin r → Bool)) fun i => y (lo i)
  let high (y : ↥(seenHalf ω) → ℝ) := (∑ j, y (hi j)) / m
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  have left : |low x - low y| ≤ ‖x - y‖ := average_contract lo x y
  have right : |high x - high y| ≤ ‖x - y‖ := by
    simpa only [high, expectation_uniformVec_fin] using average_contract hi x y
  have mid : max |high x / 2 - high y / 2| |low x / 2 - low y / 2| ≤ ‖x - y‖ / 2 := by
    rw [abs_le] at left right
    simp only [max_le_iff, abs_le]
    constructor <;> constructor <;> linarith only [left.1, left.2, right.1, right.2]
  have upper := abs_max_sub_max_le_max (high x / 2 - t) (low x / 2)
    (high y / 2 - t) (low y / 2)
  have lower := abs_min_sub_min_le_max (high x / 2 + t) (low x / 2)
    (high y / 2 + t) (low y / 2)
  rw [sub_sub_sub_cancel_right] at upper
  rw [add_sub_add_right_eq_sub] at lower
  change |(low x + towardsZero t ((high x - low x) / 2)) -
    (low y + towardsZero t ((high y - low y) / 2))| ≤ _
  rw [splitThreshold, splitThreshold, add_sub_add_comm]
  exact (abs_add_le _ _).trans
    ((add_le_add (upper.trans mid) (lower.trans mid)).trans_eq (by ring))

private theorem chooseBlockSize {c d E : ℝ} (hc : 0 < c) (hcd : c < d) (hE : 0 < E)
    (G : ℝ) :
    ∃ (a : ℝ) (N : ℕ), 0 < a ∧ 0 < N ∧
      c * ((1 + a) * E + (1 + a⁻¹) * G / N) < d * E := by
  let a := (d - c) / (2 * c)
  have ha : 0 < a := div_pos (sub_pos.mpr hcd) (by positivity)
  have close : c * (1 + a) < d := by
    unfold a
    field_simp
    linarith only [hcd]
  have gap : 0 < d * E - c * ((1 + a) * E) := by
    rw [← mul_assoc]
    exact sub_pos.mpr (mul_lt_mul_of_pos_right close hE)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 (c * ((1 + a⁻¹) * G) / (d * E - c * ((1 + a) * E))))
  have pos : 0 < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have room := (div_lt_iff₀ gap).mp ((le_max_right _ _).trans_lt hN)
  refine ⟨a, N, ha, by exact_mod_cast pos, ?_⟩
  rw [mul_add, ← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ pos]
  exact room.trans_eq (mul_comm _ _)

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Aggregate every coefficient on a copy or a repetition of the same original unit. -/
private theorem block_obstruction {p : Ω → ℝ} (hp : IsProbVec p) (A : Ω → Finset ι)
    {R : ℝ} (large : ∀ w : (ω : Ω) → A ω → ℝ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
      R < samplingError p A (fun _ => uniformVec ι) (weighting w) x)
    {N k : ℕ} (hN : 0 < N) (a : Ω → ℝ) (w : (ω : Ω) → ↥(blockDraw N (A ω)) × Fin k → ℝ) :
    ∃ z : ι × Fin N → ℝ, (∀ i, |z i| = 1) ∧
      R < outcomeError p (fun _ j => (j.1 : ι × Fin N)) (fun _ => uniformVec (ι × Fin N))
        (fun ω y => a ω + weighting w ω y) (fun i => Measure.dirac (z i)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let S (ω) := ↥(blockDraw N (A ω)) × Fin k
  let pos (ω) (j : S ω) : A ω := ⟨j.1.val.1, (mem_product.mp j.1.property).1⟩
  let v (ω) (i : A ω) := ∑ j, if pos ω j = i then w ω j else 0
  obtain ⟨x, hx, big⟩ := large v
  let dup (j : ι × Fin N) := x j.1
  have eq (ω) : weighting v ω (fun i => x i) = weighting w ω (fun j => dup j.1) := by
    simp only [weighting, v, sum_mul]
    rw [sum_comm]
    simp [ite_mul, pos, dup]
    rfl
  have target : (∑ j, uniformVec (ι × Fin N) j * dup j) = ∑ i, uniformVec ι i * x i := by
    change expectation _ dup = expectation _ x
    rw [expectation_uniformVec_prod]
    apply congrArg (expectation _)
    funext i
    exact expectation_const_of_sum (isProbVec_uniformVec (α := Fin N)).sum_eq_one (x i)
  obtain ⟨z, hz, le⟩ := exists_affine_error_ge_at_sign (S := S) hp
    (fun _ j => (j.1 : ι × Fin N)) (fun _ => uniformVec (ι × Fin N)) w a dup
  refine ⟨z, fun i => ?_, lt_of_lt_of_le ?_ le⟩
  · rcases hz with rfl | rfl <;> simpa only [dup, Pi.neg_apply, abs_neg] using hx i.1
  · rw [outcomeError_dirac, target]
    simpa only [samplingError, eq] using big

private theorem sufficient_block_size {p : Ω → ℝ} (hp : IsProbVec p) (A : Ω → Finset ι)
    (Q : Method fun ω => ↥(A ω)) (L : ℝ≥0) {c d E : ℝ}
    (hc : 0 < c) (hcd : c < d) (hd : d < π / 2)
    (small : ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) →
      samplingError p A (fun _ => uniformVec ι) Q x ≤ E)
    (large : ∀ w : (ω : Ω) → A ω → ℝ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
      d * E < samplingError p A (fun _ => uniformVec ι) (weighting w) x) :
    ∃ (a : ℝ) (N : ℕ), 0 < E ∧ 0 < a ∧ 0 < N ∧
      c * ((1 + a) * E + (1 + a⁻¹) * (L : ℝ) ^ 2 *
        (expectation p fun ω => ((A ω).card : ℝ)) / N) < d * E := by
  have hE : 0 < E := by
    obtain ⟨w, hw⟩ := exists_weights_of_abs_le hp A (fun _ => uniformVec ι)
      (B := fun _ => 1) (fun _ => zero_le_one)
    obtain ⟨x, hx, bound⟩ := hw Q
    obtain ⟨z, hz, far⟩ := large w
    have strict := (far.trans_le (bound z fun i => (hz i).le)).trans_le
      (mul_le_mul_of_nonneg_left (small x hx) (by positivity : 0 ≤ π / 2))
    exact lt_of_not_ge fun h => strict.not_ge (mul_le_mul_of_nonpos_right hd.le h)
  obtain ⟨a, N, ha, hN, h⟩ := chooseBlockSize hc hcd hE
    ((L : ℝ) ^ 2 * (expectation p fun ω => ((A ω).card : ℝ)))
  exact ⟨a, N, hE, ha, hN, by simpa only [mul_assoc] using h⟩

/-- Sharpness under second moments alone. The same enlarged population
and draw law handle every positive number of observations per unit. -/
theorem affineWeightingHalfPiIsSharpMoments : AffineWeightingHalfPiIsSharpMoments := by
  intro c hc
  obtain ⟨d, hcd, hd⟩ := exists_between (max_lt hc (by positivity : 0 < π / 2))
  obtain ⟨c', hcc, hc'd⟩ := exists_between hcd
  obtain ⟨r, m, t, E, hr, few, large⟩ := exists_outcomeError_halfMethod_lt hd
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let Ω := Fin r × (Fin m → Fin r → Bool)
  let ι := Fin r → Bool
  let p := uniformVec Ω
  let A : Ω → Finset ι := seenHalf
  let b (_ : Ω) := uniformVec ι
  let Q : Method (fun ω => ↥(A ω)) := halfMethod t
  have hp : IsProbVec p := isProbVec_uniformVec
  have small (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) : samplingError p A b Q x ≤ E := by
    have h := few (fun i => Measure.dirac (x i)) fun i => ⟨inferInstance, by
      rw [ae_dirac_eq]
      exact hx i⟩
    rw [outcomeError_dirac] at h
    exact h
  obtain ⟨a, N, hE, ha, hN, strict⟩ := sufficient_block_size hp A Q 1
    ((le_max_right _ _).trans_lt hcc) hc'd hd small large
  let B (ω) := blockDraw N (A ω)
  let G := (1 + a) * E + (1 + a⁻¹) * ((1 : ℝ≥0) : ℝ) ^ 2 *
    (expectation p fun ω => ((A ω).card : ℝ)) / N
  have hG : 0 < G := by
    have hcard : 0 ≤ expectation p (fun ω => ((A ω).card : ℝ)) :=
      expectation_nonneg hp.nonneg fun _ => by positivity
    unfold G
    positivity
  have target : blockTarget N b = (fun _ => uniformVec (ι × Fin N)) :=
    funext fun _ => funext fun z => (uniformVec_prod_apply z).symm
  refine ⟨Ω, ι × Fin N, inferInstance, inferInstance, p, B, G, hp, hG, fun k hk => ?_⟩
  let slot : Fin k := ⟨0, hk⟩
  refine ⟨blockEstimate A N slot Q, ?_, ?_, ?_⟩
  · intro ω
    unfold blockEstimate
    apply (lipschitzWith_halfMethod t ω).continuous.comp
    unfold expectation
    fun_prop
  · intro P hP
    obtain ⟨cube, ig, risk⟩ := blockAverageRiskBound p A b Q 1 hp (lipschitzWith_halfMethod t)
      N k slot hN a ha P hP
    rw [target] at ig risk
    exact ⟨ig, risk.trans (add_le_add
      (mul_le_mul_of_nonneg_left (small _ cube) (by positivity)) le_rfl)⟩
  · intro a₀ w
    obtain ⟨z, hz, far⟩ := block_obstruction hp A large hN a₀ w
    exact ⟨z, hz, ((mul_lt_mul_of_pos_right hcc hG).trans strict).trans far⟩

/-- Second-moment sharpness in the vector risk comparison, already with
unit loss on a single mean and arbitrary draw-dependent intercepts. -/
theorem affineVectorWeightingHalfPiIsSharpMoments :
    AffineVectorWeightingHalfPiIsSharpMoments := by
  intro c hc
  obtain ⟨Ω, ι, _, _, p, A, E, hp, _, all⟩ := affineWeightingHalfPiIsSharpMoments c hc
  refine ⟨Ω, ι, inferInstance, inferInstance, p, A, hp, fun k hk => ?_⟩
  obtain ⟨Q, cont, small, large⟩ := all k hk
  refine ⟨fun ω y _ => Q ω y, fun ω => continuous_pi fun _ => cont ω,
    fun P hP => (small P hP).1, fun a W => ?_⟩
  obtain ⟨x, hx, gap⟩ := large (fun ω => a ω ()) (fun ω => W ω ())
  refine ⟨x, hx, fun P hP => ?_⟩
  rw [vectorOutcomeError_unitMean, vectorOutcomeError_unitMean]
  refine lt_of_le_of_lt ?_ gap
  apply le_trans _ (mul_le_mul_of_nonneg_left (small P hP).2 (le_max_right _ _))
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (expectation_nonneg hp.nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)

end

end WeightedMeans.Statistics.Estimation
