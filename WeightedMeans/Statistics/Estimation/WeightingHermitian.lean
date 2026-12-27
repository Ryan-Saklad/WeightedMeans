module

public import WeightedMeans.Statistics.Estimation.WeightingHermitianStatement
public import WeightedMeans.Statistics.Estimation.WeightingPhaseUpper
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

@[expose] public section

/-! # Draw-dependent Hermitian loss

Rotate the error vector into the eigenbasis of its loss. The resulting
scalar design assigns each direction the draw mass times its eigenvalue.
One application of the scalar theorem keeps the unknown population common
to all directions. Zero eigenvalues and an empty output space need no
separate normalization. The corresponding real reduction is developed in
`WeightingVector`.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real
open scoped ComplexOrder
open scoped Classical
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w z

namespace ComplexDesign

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
  [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
  {p : Ω → ℝ} {L : Ω → Matrix κ κ ℂ}

/-- One unitary basis change for each draw. -/
structure EigenDesign (L : Ω → Matrix κ κ ℂ) where
  U : Ω → Matrix κ κ ℂ
  weight : Ω → κ → ℝ
  nonneg : ∀ ω i, 0 ≤ weight ω i
  inverse : ∀ ω, U ω * (U ω)ᴴ = 1
  loss : ∀ ω x, hermitianLoss (L ω) x =
    ∑ i, weight ω i * ‖(U ω *ᵥ x) i‖ ^ 2

omit [Fintype Ω] in
theorem eigenDesign_nonempty (hL : ∀ ω, (L ω).PosSemidef) : Nonempty (EigenDesign L) := by
  let V (ω) : Matrix κ κ ℂ := (hL ω).1.eigenvectorUnitary
  let d (ω) := (hL ω).1.eigenvalues
  refine ⟨⟨fun ω => (V ω)ᴴ, d, fun ω i => (hL ω).eigenvalues_nonneg i, ?_, ?_⟩⟩
  · intro ω
    rw [conjTranspose_conjTranspose]
    exact Unitary.coe_star_mul_self (hL ω).1.eigenvectorUnitary
  · intro ω x
    have spec : L ω = V ω * diagonal (fun i => (d ω i : ℂ)) * (V ω)ᴴ := by
      simpa only [V, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        RCLike.ofReal_eq_complex_ofReal, Function.comp_def] using (hL ω).1.spectral_theorem
    have starId : star x ᵥ* V ω = star ((V ω)ᴴ *ᵥ x) := by
      rw [star_mulVec, conjTranspose_conjTranspose]
    rw [hermitianLoss, spec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, starId,
      dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mulVec_diagonal, Complex.sq_norm, Complex.normSq_apply]
    ring

namespace EigenDesign

def masses (T : EigenDesign L) (p : Ω → ℝ) (o : Ω × κ) : ℝ := p o.1 * T.weight o.1 o.2

theorem masses_nonneg (T : EigenDesign L) (hp : IsProbVec p) : 0 ≤ T.masses p :=
  fun o => mul_nonneg (hp.nonneg o.1) (T.nonneg o.1 o.2)

def target (T : EigenDesign L) (B : Ω → Matrix κ ι ℂ) (o : Ω × κ) : ι → ℂ :=
  (T.U o.1 * B o.1) o.2

def transform (T : EigenDesign L) (Q : ComplexVectorMethod S κ) :
    ComplexMethod (fun o : Ω × κ => S o.1) :=
  fun o y => (T.U o.1 *ᵥ Q o.1 y) o.2

def weights (T : EigenDesign L) (w : (o : Ω × κ) → S o.1 → ℂ)
    (ω : Ω) : Matrix κ (S ω) ℂ :=
  (T.U ω)ᴴ * Matrix.of (fun i => w (ω, i))

omit [Fintype Ω] in
theorem coordinate (T : EigenDesign L) (w : (o : Ω × κ) → S o.1 → ℂ)
    (ω : Ω) (i : κ) (y : S ω → ℂ) :
    complexWeighting (S := fun o : Ω × κ => S o.1) w (ω, i) y =
      (T.U ω *ᵥ complexVectorWeighting (T.weights (S := S) w) ω y) i := by
  rw [complexVectorWeighting, weights, mulVec_mulVec, ← Matrix.mul_assoc, T.inverse, Matrix.one_mul]
  rfl

theorem expand (T : EigenDesign L) (p : Ω → ℝ) (F : Ω × κ → ℝ) :
    expectation (T.masses p) F =
      expectation p fun ω => ∑ i, T.weight ω i * F (ω, i) := by
  simp only [expectation, Fintype.sum_prod_type, masses, Finset.mul_sum, mul_assoc]

omit [∀ ω, Fintype (S ω)] in
theorem sampling (T : EigenDesign L) (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
    (Q : ComplexVectorMethod S κ) (R : ComplexMethod (fun o : Ω × κ => S o.1))
    (h : ∀ ω i y, R (ω, i) y = (T.U ω *ᵥ Q ω y) i) (x : ι → ℂ) :
    complexSamplingError (T.masses p) (fun o => J o.1) (T.target B) R x =
      hermitianSamplingError p J B L Q x := by
  rw [complexSamplingError, T.expand, hermitianSamplingError]
  apply congrArg (expectation p)
  funext ω
  rw [T.loss, mulVec_sub, mulVec_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h]
  rfl

theorem outcomes (T : EigenDesign L) (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
    (Q : ComplexVectorMethod S κ) (R : ComplexMethod (fun o : Ω × κ => S o.1))
    (h : ∀ ω i y, R (ω, i) y = (T.U ω *ᵥ Q ω y) i) (P : ι → Measure ℂ)
    (hint : ∀ ω i (c : ℂ), Integrable (fun y => ‖R (ω, i) y - c‖ ^ 2)
      (Measure.pi fun j => P (J ω j))) :
    complexOutcomeError (T.masses p) (fun o => J o.1) (T.target B) R P =
      hermitianOutcomeError p J B L Q P := by
  rw [complexOutcomeError, T.expand, hermitianOutcomeError]
  apply congrArg (expectation p)
  funext ω
  simp only [T.loss, mulVec_sub, mulVec_mulVec, Pi.sub_apply, ← h]
  rw [integral_finsetSum _ fun i _ => (hint ω i _).const_mul (T.weight ω i)]
  simp_rw [integral_const_mul]
  rfl

end EigenDesign

omit [Fintype ι] in
theorem integrable_finite_circle_product {D : Set (ι → ℝ)} {P : ι → Measure ℂ}
    (hp : P ∈ finiteCircleLaws D) {I : Type w} [Fintype I] (J : I → ι)
    (f : (I → ℂ) → ℝ) : Integrable f (Measure.pi fun j => P (J j)) := by
  obtain ⟨_, _, hP⟩ := hp
  have prob (i) : IsProbabilityMeasure (P i) := (hP i).1
  choose F hF using fun i => (hP i).2
  have all : ∀ᵐ y ∂(Measure.pi fun j => P (J j)), ∀ j, y j ∈ F (J j) :=
    ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (μ := fun j => P (J j)) (i := j)).eventually
      (p := fun t => t ∈ F (J j))
      ((mem_ae_iff_prob_eq_one (hF (J j)).1.measurableSet).2 (hF (J j)).2.1)
  have h : IntegrableOn f {y | ∀ j, y j ∈ F (J j)} (Measure.pi fun j => P (J j)) :=
    IntegrableOn.of_finite (Set.Finite.pi' (fun j => (hF (J j)).1))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem all] at h

omit [Fintype ι] in
theorem integrable_complex_weighting_sq {D : Set (ι → ℝ)} {P : ι → Measure ℂ}
    (hp : P ∈ complexOutcomeLaws D) {I : Type w} [Fintype I]
    (J : I → ι) (w : I → ℂ) (c : ℂ) :
    Integrable (fun y : I → ℂ => ‖∑ j, w j * y j - c‖ ^ 2) (Measure.pi fun j => P (J j)) := by
  obtain ⟨_, _, hP⟩ := hp
  have prob (i) : IsProbabilityMeasure (P i) := (hP i).1
  have one (j : I) : MemLp (fun y : I → ℂ => w j * y j) 2 (Measure.pi fun j => P (J j)) := by
    have h : MemLp (fun t => t) 2 (P (J j)) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (hP (J j)).2.1
    exact (h.comp_measurePreserving (measurePreserving_eval (fun j => P (J j)) j)).const_mul (w j)
  have sum : MemLp (fun y : I → ℂ => ∑ j, w j * y j) 2 (Measure.pi fun j => P (J j)) :=
    memLp_finsetSum _ fun j _ => one j
  have diff := sum.sub (memLp_const c)
  exact (memLp_two_iff_integrable_sq_norm diff.aestronglyMeasurable).mp diff

end ComplexDesign

open ComplexDesign

/-- The factor survives simultaneous estimation of all target components under
a draw-dependent Hermitian loss. -/
theorem hermitianWeightingWithinFourDivPi : HermitianWeightingWithinFourDivPi.{u, v, w, z} := by
  intro Ω ι S κ _ _ _ _ p J B L D hp hL cD kD ne
  obtain ⟨T⟩ := eigenDesign_nonempty hL
  obtain ⟨w, bound⟩ := exact_of_nonneg (S := fun o => S o.1) (T.masses_nonneg hp)
    (fun o => J o.1) (T.target B) cD kD ne
  refine ⟨T.weights (S := S) w, fun Q R h x hx => ?_⟩
  rw [← T.sampling p J B _ _ (T.coordinate (S := S) w)]
  exact bound (T.transform Q) R (fun y hy =>
    (T.sampling p J B Q (T.transform Q) (fun _ _ _ => rfl) y).trans_le (h y hy)) x hx

/-- A guarantee on finite circle laws for an arbitrary vector-valued method
controls the vector weighting for all admissible second moments. -/
theorem hermitianWeightingOutcomesWithinFourDivPi :
    HermitianWeightingOutcomesWithinFourDivPi.{u, v, w, z} := by
  intro Ω ι S κ _ _ _ _ p J B L D hp hL cD kD ne
  obtain ⟨T⟩ := eigenDesign_nonempty hL
  obtain ⟨w, bound⟩ := outcomes_of_nonneg (S := fun o => S o.1) (T.masses_nonneg hp)
    (fun o => J o.1) (T.target B) cD kD ne
  refine ⟨T.weights (S := S) w, fun Q R h P hP => ?_⟩
  have wt := T.outcomes p J B (complexVectorWeighting (T.weights (S := S) w))
    (complexWeighting w) (T.coordinate (S := S) w) P
    (fun ω i c => integrable_complex_weighting_sq hP (J ω) (w (ω, i)) c)
  rw [← wt]
  refine bound (T.transform Q) R (fun P' hP' => ?_) P hP
  rw [T.outcomes p J B Q (T.transform Q) (fun _ _ _ => rfl) P'
    (fun ω _ _ => integrable_finite_circle_product hP' (J ω) _)]
  exact h P' hP'

end WeightedMeans.Statistics.Estimation
