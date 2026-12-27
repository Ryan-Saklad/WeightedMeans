module

public import WeightedMeans.Statistics.Estimation.WeightingBlocksStatement
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
public import WeightedMeans.Foundations.Probability.UniformLaws
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Risk of a method applied to empirical block means

The laws in a block need not be identical. Independence and a unit
second-moment bound make the squared deviation of the average at most
the reciprocal of the block size. Sum these deviations over the selected
blocks to control any Lipschitz method on their vector of averages.

For a related repeated-observation reduction see L. Plaskota, *Worst Case
Complexity of Problems with Random Information Noise*, Journal of Complexity
12 (1996), proof of Theorem 3, p. 428, doi:10.1006/jcom.1996.0026. There the
underlying observations are repeated with Gaussian noise. The distinct units
here can have different means as well as different distributions.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal

universe u v w

noncomputable section

private theorem empirical_mean_error {I : Type*} [Fintype I] {P : I → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] (hm : ∀ i, Integrable (fun t => t ^ 2) (P i))
    (hb : ∀ i, ∫ t, t ^ 2 ∂P i ≤ 1) {N : ℕ} (hN : 0 < N)
    {e : Fin N → I} (he : Function.Injective e) :
    let m := expectation (uniformVec (Fin N)) fun j => ∫ t, t ∂P (e j)
    let F (y : I → ℝ) := (expectation (uniformVec (Fin N)) (fun j => y (e j)) - m) ^ 2
    Integrable F (Measure.pi P) ∧ ∫ y, F y ∂Measure.pi P ≤ 1 / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let R (j) := P (e j)
  let w := uniformVec (Fin N)
  let m := expectation w fun j => ∫ t, t ∂R j
  let g (y : Fin N → ℝ) := (expectation w y - m) ^ 2
  let proj (y : I → ℝ) (j) := y (e j)
  have pres : MeasurePreserving proj (Measure.pi P) (Measure.pi R) :=
    ⟨Measurable.of_eval fun j => measurable_pi_apply _, map_comp_pi_of_injective he⟩
  have mem (j) : MemLp (fun t => t) 2 (R j) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (hm (e j))
  have sum : MemLp (fun y : Fin N → ℝ => expectation w y) 2 (Measure.pi R) :=
    memLp_finsetSum _ fun j _ =>
      ((mem j).comp_measurePreserving (measurePreserving_eval R j)).const_mul (w j)
  have ig : Integrable g (Measure.pi R) := (sum.sub (memLp_const m)).integrable_sq
  have push := integral_map pres.measurable.aemeasurable
    (f := g) (by rw [pres.map_eq]; exact ig.aestronglyMeasurable)
  rw [pres.map_eq] at push
  refine ⟨pres.integrable_comp_of_integrable ig, push.symm.trans_le ?_⟩
  dsimp only [g, expectation]
  rw [integral_sq_sum_mul_sub mem, show (∑ j, w j * ∫ t, t ∂R j) = m from rfl, sub_self,
    zero_pow (by decide : 2 ≠ 0), zero_add]
  calc
    _ ≤ ∑ j, w j ^ 2 := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (sq_nonneg _) ((sub_le_self _ (sq_nonneg _)).trans (hb (e j)))
    _ = ∑ j, w j * (1 / (N : ℝ)) := by simp only [w, sq, uniformVec_apply, Fintype.card_fin]
    _ = _ := by rw [← sum_mul, show (∑ j, w j) = 1 from isProbVec_uniformVec.sum_eq_one, one_mul]

private theorem lipschitz_square_error {I : Type*} [Fintype I] {Q : (I → ℝ) → ℝ}
    {L : ℝ≥0} (hQ : LipschitzWith L Q) {a : ℝ} (ha : 0 < a) (x y : I → ℝ) (b : ℝ) :
    (Q y - b) ^ 2 ≤ (1 + a) * (Q x - b) ^ 2 +
      (1 + a⁻¹) * (L : ℝ) ^ 2 * ∑ i, (y i - x i) ^ 2 := by
  have nonneg : 0 ≤ ∑ i, (y i - x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have dist : ‖y - x‖ ≤ √(∑ i, (y i - x i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, Pi.sub_apply]
    exact abs_le_sqrt (single_le_sum (f := fun i => (y i - x i) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have lip := hQ.dist_le_mul y x
  rw [Real.dist_eq, dist_eq_norm] at lip
  have sqBound : (Q y - Q x) ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i, (y i - x i) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _)
      (lip.trans (mul_le_mul_of_nonneg_left dist L.coe_nonneg)) 2
    rwa [sq_abs, mul_pow, sq_sqrt nonneg] at this
  calc
    _ ≤ (1 + a) * (Q x - b) ^ 2 + (1 + a⁻¹) * (Q y - Q x) ^ 2 := by
      field_simp
      nlinarith only [sq_nonneg (a * (Q x - b) - (Q y - Q x))]
    _ ≤ _ := by
      rw [mul_assoc (1 + a⁻¹) ((L : ℝ) ^ 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sqBound (by positivity))

private theorem integrated_lipschitz_error {I : Type*} [Fintype I]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : (I → ℝ) → ℝ} {L : ℝ≥0} (hQ : LipschitzWith L Q)
    {a : ℝ} (ha : 0 < a) (x : I → ℝ) (b : ℝ)
    {Y : X → I → ℝ} (hY : Measurable Y) (N : ℕ)
    (hb : ∀ i, Integrable (fun y => (Y y i - x i) ^ 2) μ ∧
      (∫ y, (Y y i - x i) ^ 2 ∂μ) ≤ 1 / (N : ℝ)) :
    Integrable (fun y => (Q (Y y) - b) ^ 2) μ ∧
    (∫ y, (Q (Y y) - b) ^ 2 ∂μ) ≤ (1 + a) * (Q x - b) ^ 2 +
      (1 + a⁻¹) * (L : ℝ) ^ 2 * (Fintype.card I : ℝ) / N := by
  let F (i) (y) := (Y y i - x i) ^ 2
  let C := (1 + a⁻¹) * (L : ℝ) ^ 2
  let E := (1 + a) * (Q x - b) ^ 2
  have sum : Integrable (fun y => ∑ i, F i y) μ := integrable_finsetSum _ fun i _ => (hb i).1
  have major : Integrable (fun y => E + C * ∑ i, F i y) μ :=
    (integrable_const E).add (sum.const_mul C)
  have bound (y) := lipschitz_square_error hQ ha x (Y y) b
  have ig : Integrable (fun y => (Q (Y y) - b) ^ 2) μ := by
    refine major.mono' (((hQ.continuous.measurable.comp hY).sub_const b).pow_const 2).aestronglyMeasurable
      (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact bound y
  refine ⟨ig, (integral_mono ig major bound).trans ?_⟩
  rw [integral_add (integrable_const E) (sum.const_mul C), integral_const_mul C,
    integral_finsetSum (f := F) univ (fun i _ => (hb i).1)]
  have total : (∑ i, ∫ y, F i y ∂μ) ≤ (Fintype.card I : ℝ) / N := by
    refine (sum_le_sum fun i _ => (hb i).2).trans_eq ?_
    simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [integral_const E, probReal_univ, one_smul, mul_div_assoc]
  exact add_le_add (le_refl E) (mul_le_mul_of_nonneg_left total (by unfold C; positivity : 0 ≤ C))

private theorem blockMeans_abs_le {ι : Type v} {N : ℕ} (hN : 0 < N)
    {P : ι × Fin N → Measure ℝ} (hP : P ∈ outcomeLawsBelow {fun _ => 1}) (i : ι) :
    |blockMeans P i| ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨hp, _, rfl, hm⟩ := hP
  have prob (j) := (hp j).1
  have hs (j : ι × Fin N) : |∫ t, t ∂P j| ≤ 1 := by
    have mem : MemLp (fun t => t) 2 (P j) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (hp j).2
    have var := (variance_eq_sub mem).symm.trans_ge (variance_nonneg _ _)
    simp only [Pi.pow_apply] at var
    have sq : (∫ t, t ∂P j) ^ 2 ≤ 1 := by linarith only [var, hm j]
    simpa using abs_le_sqrt sq
  have unif : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  unfold blockMeans expectation
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ unif.sum_eq_one.le)
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (unif.nonneg j)]
  exact mul_le_of_le_one_right (unif.nonneg j) (hs _)

/-- A single noisy outcome per unit is enough for the block estimator.
The laws are allowed to differ within each selected block. -/
theorem blockAverageRiskBound : BlockAverageRiskBound.{u, v} := by
  intro Ω ι _ _ p A b Q L hp hQ N k r hN a ha P hP
  refine ⟨blockMeans_abs_le hN hP, ?_⟩
  obtain ⟨hpr, _, rfl, hm⟩ := hP
  have prob (j) := (hpr j).1
  let S (ω) := ↥(blockDraw N (A ω)) × Fin k
  let J (ω) (j : S ω) := j.1.val
  let q := blockEstimate A N r Q
  let x := blockMeans P
  let base (ω) := ∑ i, b ω i * x i
  let avg (ω) (y : S ω → ℝ) (i : A ω) :=
    expectation (uniformVec (Fin N)) fun j => y (blockSlot i j, r)
  let C := (1 + a⁻¹) * (L : ℝ) ^ 2
  have target (ω) : (∑ i, blockTarget N b ω i * ∫ t, t ∂P i) = base ω := by
    rw [Fintype.sum_prod_type]
    simp only [base, blockTarget, x, blockMeans, expectation, mul_sum, mul_assoc]
  have each (ω) :
      Integrable (fun y => (q ω y - base ω) ^ 2) (Measure.pi fun j => P (J ω j)) ∧
      (∫ y, (q ω y - base ω) ^ 2 ∂Measure.pi fun j => P (J ω j)) ≤
        (1 + a) * (Q ω (fun i => x i) - base ω) ^ 2 + C * ((A ω).card : ℝ) / N := by
    have hY : Measurable (avg ω) := by unfold avg expectation; fun_prop
    have raw := integrated_lipschitz_error (μ := Measure.pi fun j => P (J ω j))
      (hQ ω) ha (fun i => x i) (base ω) hY N
    rw [← Fintype.card_coe]
    apply raw
    intro i
    let e (j : Fin N) : S ω := (blockSlot i j, r)
    have inj : Function.Injective e := fun j j' h =>
      congrArg (fun z : S ω => z.1.val.2) h
    exact empirical_mean_error (P := fun j => P (J ω j)) (fun j => (hpr _).2)
      (fun j => hm _) hN inj
  rw [IntegrableOutcomeLoss, outcomeError]
  simp only [target]
  refine ⟨fun ω => (each ω).1, (expectation_mono hp.nonneg fun ω => (each ω).2).trans_eq ?_⟩
  simp only [samplingError, expectation, sum_add_distrib, mul_add, mul_sum, sum_div]
  congr 1
  · exact sum_congr rfl fun ω _ => mul_left_comm _ _ _
  · apply sum_congr rfl
    intro ω _
    rw [← mul_div_assoc, mul_left_comm]

end

end WeightedMeans.Statistics.Estimation
