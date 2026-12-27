module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanBlocksStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRisk
public import WeightedMeans.Foundations.Probability.UniformLaws
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! # Euclidean risk of a block estimator

This is the vector form of WeightingBlocks. The squared deviation of
a block mean is the sum of its coordinate variances. The joint cap
bounds this sum once, independently of the dimension.

For repeated Gaussian information see L. Plaskota, *Worst Case Complexity
of Problems with Random Information Noise*, Journal of Complexity 12
(1996), proof of Theorem 3, p. 428, doi:10.1006/jcom.1996.0026.
The laws and means may vary within each block here.
-/

@[expose] public section

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal

universe u v w

variable {k : ℕ}

/-- The observations used in one block are distinct slots in the product
law. Summing their variances gives an inverse-block-size error term. -/
theorem empirical_mean_error {I : Type*} [Fintype I] {P : I → Measure (Score k)}
    [∀ i, IsProbabilityMeasure (P i)] (hm : ∀ i, Integrable (fun t => ‖t‖ ^ 2) (P i))
    (hb : ∀ i, ∫ t, ‖t‖ ^ 2 ∂P i ≤ 1) {N : ℕ} (hN : 0 < N)
    {e : Fin N → I} (he : Function.Injective e) :
    let m := ∑ j, uniformVec (Fin N) j • means k P (e j)
    let F (y : I → Score k) := ‖(∑ j, uniformVec (Fin N) j • y (e j)) - m‖ ^ 2
    Integrable F (Measure.pi P) ∧ ∫ y, F y ∂Measure.pi P ≤ 1 / (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let R (j) := P (e j)
  let w := uniformVec (Fin N)
  let m := ∑ j, w j • means k R j
  let g (y : Fin N → Score k) := ‖(∑ j, w j • y j) - m‖ ^ 2
  let proj (y : I → Score k) (j) := y (e j)
  have pres : MeasurePreserving proj (Measure.pi P) (Measure.pi R) := by
    refine ⟨Measurable.of_eval fun j => measurable_pi_apply _, ?_⟩
    have ind : iIndepFun (fun (i : I) (y : I → Score k) => y i) (Measure.pi P) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    unfold proj
    rw [(ind.precomp he).map_fun_eq_pi_map fun _ => (measurable_pi_apply _).aemeasurable]
    exact congrArg _ (funext fun j => (measurePreserving_eval P (e j)).map_eq)
  have mem (j) : MemLp (fun t => t) 2 (R j) :=
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (hm (e j))
  have ig : Integrable g (Measure.pi R) := integrable_sq_sum_mul_sub mem w m
  have push := integral_map pres.measurable.aemeasurable
    (f := g) (by rw [pres.map_eq]; exact ig.aestronglyMeasurable)
  rw [pres.map_eq] at push
  refine ⟨pres.integrable_comp_of_integrable ig, push.symm.trans_le ?_⟩
  unfold g
  rw [integral_sq_sum_mul_sub mem, show (∑ j, w j • means k R j) = m from rfl, sub_self,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  calc
    _ ≤ ∑ j, w j ^ 2 := sum_le_sum fun j _ =>
      mul_le_of_le_one_right (sq_nonneg _) ((sub_le_self _ (sq_nonneg _)).trans (hb (e j)))
    _ = ∑ j, w j * (1 / (N : ℝ)) := by simp only [w, sq, uniformVec_apply, Fintype.card_fin]
    _ = _ := by rw [← sum_mul, show (∑ j, w j) = 1 from isProbVec_uniformVec.sum_eq_one, one_mul]

private theorem lipschitz_square_error {I : Type*} [Fintype I] {Q : (I → Score k) → Score k}
    {L : ℝ≥0} (hQ : LipschitzWith L Q) {a : ℝ} (ha : 0 < a) (x y : I → Score k) (b : Score k) :
    ‖Q y - b‖ ^ 2 ≤ (1 + a) * ‖Q x - b‖ ^ 2 +
      (1 + a⁻¹) * (L : ℝ) ^ 2 * ∑ i, ‖y i - x i‖ ^ 2 := by
  have nonneg : 0 ≤ ∑ i, ‖y i - x i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have dist : ‖y - x‖ ≤ √(∑ i, ‖y i - x i‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    exact le_sqrt_of_sq_le (single_le_sum (f := fun i => ‖y i - x i‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i))
  have lip := hQ.dist_le_mul y x
  rw [dist_eq_norm, dist_eq_norm] at lip
  have sqBound : ‖Q y - Q x‖ ^ 2 ≤ (L : ℝ) ^ 2 * ∑ i, ‖y i - x i‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _)
      (lip.trans (mul_le_mul_of_nonneg_left dist L.coe_nonneg)) 2
    rwa [mul_pow, sq_sqrt nonneg] at this
  calc
    _ ≤ (‖Q y - Q x‖ + ‖Q x - b‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [← sub_add_sub_cancel (Q y) (Q x) b]
      exact norm_add_le _ _
    _ ≤ (1 + a) * ‖Q x - b‖ ^ 2 + (1 + a⁻¹) * ‖Q y - Q x‖ ^ 2 := by
      field_simp
      nlinarith only [sq_nonneg (a * ‖Q x - b‖ - ‖Q y - Q x‖)]
    _ ≤ _ := by
      rw [mul_assoc (1 + a⁻¹) ((L : ℝ) ^ 2)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left sqBound (by positivity))

private theorem integrated_lipschitz_error {I : Type*} [Fintype I]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {Q : (I → Score k) → Score k} {L : ℝ≥0} (hQ : LipschitzWith L Q)
    {a : ℝ} (ha : 0 < a) (x : I → Score k) (b : Score k)
    {Y : X → I → Score k} (hY : Measurable Y) (N : ℕ)
    (hb : ∀ i, Integrable (fun y => ‖Y y i - x i‖ ^ 2) μ ∧
      (∫ y, ‖Y y i - x i‖ ^ 2 ∂μ) ≤ 1 / (N : ℝ)) :
    Integrable (fun y => ‖Q (Y y) - b‖ ^ 2) μ ∧
    (∫ y, ‖Q (Y y) - b‖ ^ 2 ∂μ) ≤ (1 + a) * ‖Q x - b‖ ^ 2 +
      (1 + a⁻¹) * (L : ℝ) ^ 2 * (Fintype.card I : ℝ) / N := by
  let F (i) (y) := ‖Y y i - x i‖ ^ 2
  let C := (1 + a⁻¹) * (L : ℝ) ^ 2
  let E := (1 + a) * ‖Q x - b‖ ^ 2
  have sum : Integrable (fun y => ∑ i, F i y) μ := integrable_finsetSum _ fun i _ => (hb i).1
  have major : Integrable (fun y => E + C * ∑ i, F i y) μ :=
    (integrable_const E).add (sum.const_mul C)
  have bound (y) := lipschitz_square_error hQ ha x (Y y) b
  have ig : Integrable (fun y => ‖Q (Y y) - b‖ ^ 2) μ := by
    refine major.mono' (((hQ.continuous.measurable.comp hY).sub_const b).norm.pow_const 2).aestronglyMeasurable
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

private theorem blockMeans_norm_le {ι : Type v} {N : ℕ} (hN : 0 < N)
    {P : ι × Fin N → Measure (Score k)} (hP : P ∈ outcomeLaws k {fun _ => 1}) (i : ι) :
    ‖blockMeans k P i‖ ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨_, rfl, h⟩ := hP
  have prob (j) := (h j).1
  have hs (j : ι × Fin N) : ‖means k P j‖ ≤ 1 := by
    have mem : MemLp (fun t => t) 2 (P j) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (h j).2.1
    have sq : ‖means k P j‖ ^ 2 ≤ 1 := (mean_sq_le mem).trans (h j).2.2
    simpa using le_sqrt_of_sq_le sq
  have unif : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  unfold blockMeans
  refine (norm_sum_le _ _).trans (le_trans ?_ unif.sum_eq_one.le)
  refine sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (unif.nonneg j)]
  exact mul_le_of_le_one_right (unif.nonneg j) (hs _)

/-- At any fixed design the comparator is uniformly accurate on all
independent slot laws once its block observations are long enough. -/
theorem blockAverageRiskBound : BlockAverageRiskBound.{u, v} := by
  intro k Ω ι _ _ p A b Q L hp hQ N m r hN a ha P hP
  refine ⟨blockMeans_norm_le hN hP, ?_⟩
  obtain ⟨_, rfl, hpr⟩ := hP
  have prob (j) := (hpr j).1
  let S (ω) := ↥(blockDraw N (A ω)) × Fin m
  let J (ω) (j : S ω) := j.1.val
  let q := blockEstimate k A N r Q
  let x := blockMeans k P
  let base (ω) := ∑ i, b ω i • x i
  let avg (ω) (y : S ω → Score k) (i : A ω) :=
    ∑ j, uniformVec (Fin N) j • y (blockSlot i j, r)
  let C := (1 + a⁻¹) * (L : ℝ) ^ 2
  have target (ω) : (∑ i, blockTarget N b ω i • means k P i) = base ω := by
    rw [Fintype.sum_prod_type]
    simp only [base, blockTarget, x, blockMeans, smul_sum, mul_smul]
  have each (ω) :
      Integrable (fun y => ‖q ω y - base ω‖ ^ 2) (Measure.pi fun j => P (J ω j)) ∧
      (∫ y, ‖q ω y - base ω‖ ^ 2 ∂Measure.pi fun j => P (J ω j)) ≤
        (1 + a) * ‖Q ω (fun i => x i) - base ω‖ ^ 2 + C * ((A ω).card : ℝ) / N := by
    have hY : Measurable (avg ω) := by unfold avg; fun_prop
    have raw := integrated_lipschitz_error (μ := Measure.pi fun j => P (J ω j))
      (hQ ω) ha (fun i => x i) (base ω) hY N
    rw [← Fintype.card_coe]
    apply raw
    intro i
    let e (j : Fin N) : S ω := (blockSlot i j, r)
    have inj : Function.Injective e := fun j j' h =>
      congrArg (fun z : S ω => z.1.val.2) h
    exact empirical_mean_error (P := fun j => P (J ω j)) (fun j => (hpr _).2.1)
      (fun j => (hpr _).2.2) hN inj
  rw [IntegrableOutcomeLoss, outcomeError]
  simp only [target]
  refine ⟨fun ω => (each ω).1, (expectation_mono hp.nonneg fun ω => (each ω).2).trans_eq ?_⟩
  simp only [error, expectation, sum_add_distrib, mul_add, mul_sum, sum_div]
  congr 1
  · exact sum_congr rfl fun ω _ => mul_left_comm _ _ _
  · apply sum_congr rfl
    intro ω _
    rw [← mul_div_assoc, mul_left_comm]

/-- The empirical averaging step is nonexpansive for the sup norm, so
the competing method retains its Lipschitz constant. -/
theorem lipschitzWith_blockEstimate {Ω : Type u} {ι : Type v}
    {A : Ω → Finset ι} {N m : ℕ} {Q : Method k fun ω => ↥(A ω)} {L : ℝ≥0}
    {ω : Ω} (hQ : LipschitzWith L (Q ω)) (hN : 0 < N) (r : Fin m) :
    LipschitzWith L (blockEstimate k A N r Q ω) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have prob : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  apply LipschitzWith.of_dist_le_mul
  intro y z
  unfold blockEstimate
  refine (hQ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [Pi.sub_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j, uniformVec (Fin N) j * ‖y - z‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (prob.nonneg j)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) (blockSlot i j, r))
        (prob.nonneg j)
    _ = _ := by rw [← sum_mul, prob.sum_eq_one, one_mul]

end WeightedMeans.Statistics.Estimation.EuclideanMean
