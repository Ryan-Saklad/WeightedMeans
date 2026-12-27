module

public import WeightedMeans.Statistics.Estimation.WeightingVectorStatement
import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

@[expose] public section

/-! # A single hard input for every output coordinate

In each draw rotate the output by an orthogonal eigenbasis for its loss.
Give the resulting scalar task for direction `k` mass equal to the draw
probability times its `k`th eigenvalue. Normalizing these masses and
applying the scalar theorem once supplies one adverse input for the entire
vector. Rotate the weights back, including along the zero eigenspaces.

The scalar comparison theorems used here are `weightingWithinHalfPi`
and `exists_weights_of_second_moments_le`. The random-design model goes
back to Chen, Valiant and Valiant (NeurIPS 2020, arXiv:1911.03605).
Computing a good scalar semilinear estimator is also studied by
Brown-Cohen (NeurIPS 2021, arXiv:2112.13832).
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real
open scoped Classical
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w z

noncomputable section

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
  [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]

/-- A spare zero-mass coordinate permits empty output types. When all
masses vanish, normalization can use any law and an overall scale zero. -/
private theorem normalizeDirections {p : Ω → ℝ} (hp : IsProbVec p)
    {d : Ω → κ → ℝ} (hd : ∀ ω i, 0 ≤ d ω i) :
    ∃ (c : ℝ) (q : Ω × Option κ → ℝ), 0 ≤ c ∧ IsProbVec q ∧
      ∀ F : Ω × Option κ → ℝ, c * expectation q F =
        expectation p fun ω => ∑ i, d ω i * F (ω, some i) := by
  let a (x : Ω × Option κ) := p x.1 * x.2.elim 0 (d x.1)
  have ha (x) : 0 ≤ a x := by
    rcases x with ⟨ω, _ | i⟩
    · exact mul_nonneg (hp.nonneg ω) le_rfl
    · exact mul_nonneg (hp.nonneg ω) (hd ω i)
  suffices ∃ (c : ℝ) (q : Ω × Option κ → ℝ), 0 ≤ c ∧ IsProbVec q ∧ ∀ x, c * q x = a x by
    obtain ⟨c, q, hc, hq, eq⟩ := this
    refine ⟨c, q, hc, hq, fun F => ?_⟩
    rw [expectation, Finset.mul_sum]
    simp only [← mul_assoc, eq, Fintype.sum_prod_type, Fintype.sum_option, a, Option.elim_none,
      Option.elim_some, expectation, Finset.mul_sum, mul_zero, zero_mul, zero_add]
  have sum := Finset.sum_nonneg (s := Finset.univ) fun i _ => ha i
  rcases sum.eq_or_lt with h | h
  · have := hp.nonempty
    refine ⟨0, uniformVec _, le_rfl, isProbVec_uniformVec, fun x => ?_⟩
    rw [zero_mul]
    exact le_antisymm (ha x) ((Finset.single_le_sum (f := a)
      (fun i _ => ha i) (Finset.mem_univ x)).trans h.ge)
  · refine ⟨_, (fun x => a x / ∑ i, a i), h.le, ⟨fun x => div_nonneg (ha x) h.le, ?_⟩,
      fun x => mul_div_cancel₀ _ h.ne'⟩
    rw [← Finset.sum_div, div_self h.ne']

variable {p : Ω → ℝ} {L : Ω → Matrix κ κ ℝ}

/-- A simultaneous reduction of the quadratic loss to a weighted scalar
problem, with one orthogonal change of coordinates per draw. -/
private structure DirectionDesign (p : Ω → ℝ) (L : Ω → Matrix κ κ ℝ) where
  U : Ω → Matrix κ κ ℝ
  d : Ω → κ → ℝ
  c : ℝ
  q : Ω × Option κ → ℝ
  nonneg : 0 ≤ c
  prob : IsProbVec q
  inverse : ∀ ω, U ω * (U ω)ᵀ = 1
  quad : ∀ ω x, x ⬝ᵥ L ω *ᵥ x = ∑ i, d ω i * ((U ω *ᵥ x) i) ^ 2
  expand : ∀ F : Ω × Option κ → ℝ, c * expectation q F =
    expectation p fun ω => ∑ i, d ω i * F (ω, some i)

omit [Fintype Ω] in
/-- Real quadratic loss as nonnegative weights on orthogonal directions.
Zero eigenvalues do not require dropping any output directions. -/
theorem exists_real_loss_factorization (hL : ∀ ω, (L ω).PosSemidef) :
    ∃ (U : Ω → Matrix κ κ ℝ) (d : Ω → κ → ℝ),
      (∀ ω i, 0 ≤ d ω i) ∧ (∀ ω, U ω * (U ω)ᵀ = 1) ∧
      ∀ ω x, x ⬝ᵥ L ω *ᵥ x = ∑ i, d ω i * ((U ω *ᵥ x) i) ^ 2 := by
  classical
  let V (ω) : Matrix κ κ ℝ := (hL ω).1.eigenvectorUnitary
  let d (ω) := (hL ω).1.eigenvalues
  refine ⟨(fun ω => (V ω)ᵀ), d, fun ω i => (hL ω).eigenvalues_nonneg i, ?_, ?_⟩
  · intro ω
    rw [transpose_transpose]
    have h : (V ω)ᴴ * V ω = 1 := Unitary.coe_star_mul_self (hL ω).1.eigenvectorUnitary
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  · intro ω x
    have spec : L ω = V ω * diagonal (d ω) * (V ω)ᵀ := by
      simpa only [V, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
        using (hL ω).1.spectral_theorem
    rw [spec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal, sq, mul_left_comm]

private theorem directionDesign_nonempty (hp : IsProbVec p) (hL : ∀ ω, (L ω).PosSemidef) :
    Nonempty (DirectionDesign p L) := by
  obtain ⟨U, d, hd, inv, quad⟩ := exists_real_loss_factorization hL
  obtain ⟨c, q, hc, hq, expand⟩ := normalizeDirections hp hd
  exact ⟨⟨U, d, c, q, hc, hq, inv, quad, expand⟩⟩

namespace DirectionDesign

private def target (T : DirectionDesign p L) (B : Ω → Matrix κ ι ℝ) (x : Ω × Option κ) : ι → ℝ :=
  x.2.elim 0 (fun i => (T.U x.1 * B x.1) i)

private def project (T : DirectionDesign p L) (Q : VectorMethod S κ) :
    Method (fun x : Ω × Option κ => S x.1) :=
  fun x y => x.2.elim 0 (T.U x.1 *ᵥ Q x.1 y)

private def liftWeights (T : DirectionDesign p L) (w : (x : Ω × Option κ) → S x.1 → ℝ)
    (ω : Ω) : Matrix κ (S ω) ℝ :=
  (T.U ω)ᵀ * Matrix.of (fun i => w (ω, some i))

private theorem coordinate (T : DirectionDesign p L) (w : (x : Ω × Option κ) → S x.1 → ℝ)
    (ω : Ω) (i : κ) (y : S ω → ℝ) :
    weighting (S := fun x : Ω × Option κ => S x.1) w (ω, some i) y =
      (T.U ω *ᵥ vectorWeighting (T.liftWeights (S := S) w) ω y) i := by
  rw [vectorWeighting, liftWeights, mulVec_mulVec, ← Matrix.mul_assoc, T.inverse, Matrix.one_mul]
  rfl

private theorem scalarSampling (T : DirectionDesign p L) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ)
    (R : Method (fun x : Ω × Option κ => ↥(A x.1)))
    (h : ∀ ω i y, R (ω, some i) y = (T.U ω *ᵥ Q ω y) i) (x : ι → ℝ) :
    T.c * samplingError T.q (fun z : Ω × Option κ => A z.1) (T.target B) R x =
      vectorSamplingError p A B L Q x := by
  rw [samplingError, T.expand, vectorSamplingError]
  apply congrArg (expectation p)
  funext ω
  rw [T.quad, mulVec_sub, mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]
  rfl

end DirectionDesign

/-- Draw-dependent positive semidefinite loss and a vector target, with
arbitrary observations of a subset of the unknown coordinates. -/
theorem vectorWeightingWithinHalfPi : VectorWeightingWithinHalfPi.{u, v, z} := by
  intro Ω ι κ _ _ _ p A B L D hp hL cD kD ne
  obtain ⟨T⟩ := directionDesign_nonempty hp hL
  obtain ⟨w, hw⟩ := weightingWithinHalfPi T.q (fun x => A x.1) (T.target B) D T.prob cD kD ne
  refine ⟨T.liftWeights (S := fun ω => ↥(A ω)) w, fun Q => ?_⟩
  obtain ⟨x, hx, bound⟩ := hw (T.project Q)
  refine ⟨x, hx, fun y hy => ?_⟩
  have le := mul_le_mul_of_nonneg_left (bound y hy) T.nonneg
  rw [T.scalarSampling A B (vectorWeighting (T.liftWeights (S := fun ω => ↥(A ω)) w)) (weighting w)
      (T.coordinate (S := fun ω => ↥(A ω)) w),
    mul_left_comm T.c (π / 2), T.scalarSampling A B Q (T.project Q) (fun _ _ _ => rfl)] at le
  exact le

private theorem pairSupport_ae {P : Measure ℝ} [IsProbabilityMeasure P] {a : ℝ}
    (h : P {a, -a} = 1) : ∀ᵐ t ∂P, t ∈ ({a, -a} : Set ℝ) :=
  (mem_ae_iff_prob_eq_one (by measurability : MeasurableSet ({a, -a} : Set ℝ))).2 h

omit [Fintype ι] in
private theorem twoPointOutcomeLaws_mem {D : Set (ι → ℝ)} {P : ι → Measure ℝ}
    (hp : P ∈ outcomeLaws D) (two : ∀ i, ∃ a, P i {a, -a} = 1) :
    P ∈ twoPointOutcomeLaws D := by
  choose a ha using two
  refine ⟨hp, a, ?_, ha⟩
  have eq : (fun i => (a i) ^ 2) = (fun i => ∫ t, t ^ 2 ∂P i) := by
    funext i
    have := (hp.1 i).1
    calc
      _ = ∫ _ : ℝ, (a i) ^ 2 ∂P i := by simp
      _ = _ := integral_congr_ae ((pairSupport_ae (ha i)).mono fun t ht => by
        rcases ht with rfl | ht
        · rfl
        · rw [Set.mem_singleton_iff] at ht
          simp [ht])
  change (fun i => (a i) ^ 2) ∈ D
  rw [eq]
  exact hp.2

omit [Fintype ι] in
/-- Every method is integrable on the common finite support of a product of
two-point laws, with no measurability requirement away from that support. -/
private theorem integrable_twoPointProduct {D : Set (ι → ℝ)} {P : ι → Measure ℝ}
    (hp : P ∈ twoPointOutcomeLaws D) {I : Type w} [Fintype I] (J : I → ι)
    (f : (I → ℝ) → ℝ) : Integrable f (Measure.pi fun j => P (J j)) := by
  obtain ⟨hP, a, _, ha⟩ := hp
  have prob (i) : IsProbabilityMeasure (P i) := (hP.1 i).1
  let s (j : I) : Set ℝ := {a (J j), -a (J j)}
  have all : ∀ᵐ y ∂(Measure.pi fun j => P (J j)), ∀ j, y j ∈ s j :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := fun j => P (J j)) (i := j)).eventually
      (p := fun t => t ∈ s j) (pairSupport_ae (ha (J j)))
  have fin (j) : (s j).Finite := Set.finite_singleton _ |>.insert _
  have h : IntegrableOn f {y | ∀ j, y j ∈ s j} (Measure.pi fun j => P (J j)) :=
    IntegrableOn.of_finite (Set.Finite.pi' fin)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem all] at h

omit [Fintype ι] in
private theorem integrable_weighting_sq {P : ι → Measure ℝ}
    (hp : ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i))
    {I : Type w} [Fintype I] (J : I → ι) (w : I → ℝ) (c : ℝ) :
    Integrable (fun y : I → ℝ => (∑ j, w j * y j - c) ^ 2) (Measure.pi fun j => P (J j)) := by
  have prob (i) : IsProbabilityMeasure (P i) := (hp i).1
  have one (j : I) : MemLp (fun y : I → ℝ => w j * y j) 2 (Measure.pi fun j => P (J j)) := by
    have h : MemLp (fun t => t) 2 (P (J j)) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (hp (J j)).2
    exact (h.comp_measurePreserving (measurePreserving_eval (fun j => P (J j)) j)).const_mul (w j)
  have sum : MemLp (fun y : I → ℝ => ∑ j, w j * y j) 2 (Measure.pi fun j => P (J j)) :=
    memLp_finsetSum _ fun j _ => one j
  exact (sum.sub (memLp_const c)).integrable_sq

private theorem DirectionDesign.scalarOutcome (T : DirectionDesign p L)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (Q : VectorMethod S κ) (R : Method (fun x : Ω × Option κ => S x.1))
    (h : ∀ ω i y, R (ω, some i) y = (T.U ω *ᵥ Q ω y) i) (P : ι → Measure ℝ)
    (hint : ∀ ω i (c : ℝ), Integrable (fun y => (R (ω, some i) y - c) ^ 2)
      (Measure.pi fun j => P (J ω j))) :
    T.c * outcomeError T.q (fun x : Ω × Option κ => J x.1) (T.target B) R P =
      vectorOutcomeError p J B L Q P := by
  rw [outcomeError, T.expand, vectorOutcomeError]
  apply congrArg (expectation p)
  funext ω
  simp only [T.quad]
  simp only [mulVec_sub, mulVec_mulVec, Pi.sub_apply, ← h]
  rw [integral_finsetSum _ fun i _ => (hint ω i _).const_mul (T.d ω i)]
  simp_rw [integral_const_mul]
  rfl

/-- One adverse family of two-point laws works across all output coordinates,
including when the weighting is evaluated at unrelated product laws. -/
theorem vectorWeightingWithinHalfPiOutcomes : VectorWeightingWithinHalfPiOutcomes.{u, v, w, z} := by
  intro Ω ι S κ _ _ _ _ p J B L D hp hL cD kD ne
  obtain ⟨T⟩ := directionDesign_nonempty hp hL
  obtain ⟨w, hw⟩ := exists_weights_of_second_moments_le (S := fun x => S x.1)
    T.prob (fun x => J x.1) (T.target B) cD kD ne
  refine ⟨T.liftWeights (S := S) w, fun Q => ?_⟩
  obtain ⟨P, hP, two, bound⟩ := hw (T.project Q)
  have hard := twoPointOutcomeLaws_mem hP two
  refine ⟨P, hard, fun P' hP' => ?_⟩
  obtain ⟨hp', d, hd, hm⟩ := hP'
  have le := mul_le_mul_of_nonneg_left (bound P' hp' d hd hm) T.nonneg
  rw [T.scalarOutcome J B (vectorWeighting (T.liftWeights (S := S) w)) (weighting w)
      (T.coordinate (S := S) w) P'
      (fun ω i c => integrable_weighting_sq hp' (J ω) (w (ω, some i)) c),
    mul_left_comm T.c (π / 2), T.scalarOutcome J B Q (T.project Q) (fun _ _ _ => rfl) P
      (fun ω _ _ => integrable_twoPointProduct hard (J ω) _)] at le
  exact le

/-- Convert a method on the original observations to one on the centered data. -/
def centeredVectorMethod (B : Ω → Matrix κ ι ℝ) (x₀ : ι → ℝ)
    (v : (ω : Ω) → S ω → ℝ) (Q : VectorMethod S κ) : VectorMethod S κ :=
  fun ω y => Q ω (y + v ω) - B ω *ᵥ x₀

omit [Fintype Ω] [Fintype κ] in
/-- Centering removes the intercept accounting for translated observations and targets. -/
theorem centered_affine (B : Ω → Matrix κ ι ℝ) (x₀ : ι → ℝ)
    (v : (ω : Ω) → S ω → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ) :
    centeredVectorMethod B x₀ v (affineWeighting (fun ω => B ω *ᵥ x₀ - W ω *ᵥ v ω) W) =
      vectorWeighting W := by
  funext ω y
  simp only [centeredVectorMethod, affineWeighting, vectorWeighting, mulVec_add]
  abel

private theorem vectorSamplingError_add (p : Ω → ℝ) (A : Ω → Finset ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (x₀ : ι → ℝ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (x : ι → ℝ) :
    vectorSamplingError p A B L Q (x + x₀) =
      vectorSamplingError p A B L
        (centeredVectorMethod B x₀ (fun ω (j : A ω) => x₀ j) Q) x := by
  rw [vectorSamplingError, vectorSamplingError]
  apply congrArg (expectation p)
  funext ω
  dsimp only [centeredVectorMethod]
  rw [mulVec_add, sub_add_eq_sub_sub, sub_right_comm]
  rfl

/-- On a shifted quadratic set, account for the known origin with a draw-specific intercept. -/
theorem affineWeightingWithinHalfPi : AffineWeightingWithinHalfPi.{u, v, z} := by
  intro Ω ι κ _ _ _ p A B L x₀ D hp hL cD kD ne
  obtain ⟨W, hW⟩ := vectorWeightingWithinHalfPi p A B L D hp hL cD kD ne
  let v (ω) (j : A ω) := x₀ j
  let c (ω) := B ω *ᵥ x₀ - W ω *ᵥ v ω
  refine ⟨c, W, fun Q => ?_⟩
  obtain ⟨x, hx, h⟩ := hW (centeredVectorMethod B x₀ v Q)
  refine ⟨x + x₀, by simpa only [shiftedSquaresIn, Set.mem_ofPred_eq, add_sub_cancel_right] using hx,
    fun y hy => ?_⟩
  have le := h (y - x₀) hy
  rw [← centered_affine B x₀ v W, ← vectorSamplingError_add, sub_add_cancel,
    ← vectorSamplingError_add] at le
  exact le

private theorem shiftedVectorOutcomeError_eq (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ) (x₀ : ι → ℝ)
    (Q : VectorMethod S κ) (P : ι → Measure ℝ) :
    shiftedVectorOutcomeError p J B L x₀ Q P =
      vectorOutcomeError p J B L (centeredVectorMethod B x₀ (fun ω j => x₀ (J ω j)) Q) P := by
  rw [shiftedVectorOutcomeError, vectorOutcomeError]
  apply congrArg (expectation p)
  funext ω
  apply integral_congr_ae
  filter_upwards with y
  dsimp only [centeredVectorMethod]
  rw [mulVec_add, sub_add_eq_sub_sub, sub_right_comm]

/-- The same centering identity applies to repeated independent observations. -/
theorem affineWeightingWithinHalfPiOutcomes : AffineWeightingWithinHalfPiOutcomes.{u, v, w, z} := by
  intro Ω ι S κ _ _ _ _ p J B L x₀ D hp hL cD kD ne
  obtain ⟨W, hW⟩ := vectorWeightingWithinHalfPiOutcomes p J B L D hp hL cD kD ne
  let v (ω) (j : S ω) := x₀ (J ω j)
  let c (ω) := B ω *ᵥ x₀ - W ω *ᵥ v ω
  refine ⟨c, W, fun Q => ?_⟩
  obtain ⟨P, hP, h⟩ := hW (centeredVectorMethod B x₀ v Q)
  refine ⟨P, hP, fun P' hP' => ?_⟩
  rw [shiftedVectorOutcomeError_eq, shiftedVectorOutcomeError_eq, centered_affine]
  exact h P' hP'

end

end WeightedMeans.Statistics.Estimation
