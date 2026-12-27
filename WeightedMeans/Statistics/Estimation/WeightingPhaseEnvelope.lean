module

public import WeightedMeans.Statistics.Estimation.WeightingPlaneForm
public import WeightedMeans.Statistics.Estimation.WeightingComplexRisk
import Mathlib.Tactic

@[expose] public section

/-! # A worst covariance for the complex design

The real minimax theorem supplies a single pair of real rows and a worst
covariance. Projecting the rows gives complex weights that respect every
moment bound. The two row probabilities are both the original draw
probability because the objective adds the two squared component errors.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Finset
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

namespace ComplexDesign

variable {Ω ι : Type*} {S : Ω → Type*}

/-- Distinguish all slots, including slots that observe the same population coordinate. -/
abbrev Place {Ω : Type*} (S : Ω → Type*) := Σ ω, S ω

def slots (S : Ω → Type*) (ω : Ω) : S ω ↪ Place S :=
  ⟨fun l => ⟨ω, l⟩, by intro l t h; simpa using h⟩

def labels (J : (ω : Ω) → S ω → ι) (l : Place S) : ι := J l.1 l.2

variable [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] {p : Ω → ℝ}
  {D : Set (ι → ℝ)} {fixed : Prop}

/-- Risk at idealized population means and upper bounds on the second moments. -/
def envelope (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (w : (ω : Ω) → S ω → ℂ) (x : ι → ℂ) (s : ι → ℝ) : ℝ :=
  expectation p fun ω =>
    ‖∑ l, w ω l * x (J ω l) - ∑ i, b ω i * x i‖ ^ 2 +
      ∑ l, ‖w ω l‖ ^ 2 * (s (J ω l) - ‖x (J ω l)‖ ^ 2)

theorem envelope_fixed (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (w : (ω : Ω) → S ω → ℂ) (x : ι → ℂ) :
    envelope p J b w x (fun i => ‖x i‖ ^ 2) =
      complexSamplingError p J b (complexWeighting w) x := by
  simp [envelope, complexSamplingError, complexWeighting]

theorem outcome_le_envelope (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (w : (ω : Ω) → S ω → ℂ) {P : ι → Measure ℂ} {s : ι → ℝ}
    (h : ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
      (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i) :
    (∀ i, ‖means P i‖ ^ 2 ≤ s i) ∧
    complexOutcomeError p J b (complexWeighting w) P ≤ envelope p J b w (means P) s := by
  have : ∀ i, IsProbabilityMeasure (P i) := fun i => (h i).1
  have mem (i : ι) : MemLp (fun z => z) 2 (P i) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr (h i).2.1
  refine ⟨fun i => (mean_sq_le (mem i)).trans (h i).2.2, ?_⟩
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp ω)
  refine le_trans (complex_risk (P := fun l => P (J ω l)) (fun l => mem (J ω l))
    (w ω) (∑ i, b ω i * means P i)).le ?_
  refine add_le_add le_rfl (sum_le_sum fun l _ => ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h (J ω l)).2.2 le_rfl) (sq_nonneg _)

variable [DecidableEq ι] [DecidableEq (Place S)]

/-- Total error of best linear prediction of the two real target components
from the selected real and imaginary components of the Gaussian copies. -/
def residual (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (m : Moments ι) : ℝ :=
  expectation p fun ω => ∑ d, linearResidual (noisyCovariance (liftIndices (labels J)) m)
    (seen ι (slots S ω)) (Sum.elim (row (b ω) d) 0)

/-- One covariance controls the entire feasible class. Singular covariance
matrices and empty or redundant lists of observations are allowed. -/
theorem exists_envelope_le_residual (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℂ) (cD : Convex ℝ D) (kD : IsCompact D)
    (ne : (complexSquaresIn D).Nonempty) (fixed : Prop) :
    ∃ (w : (ω : Ω) → S ω → ℂ) (m : Moments ι), m ∈ momentSet D fixed ∧
      ∀ (x : ι → ℂ) (s : ι → ℝ), s ∈ D → (∀ i, ‖x i‖ ^ 2 ≤ s i) →
        (fixed → ∀ i, ‖x i‖ ^ 2 = s i) → envelope p J b w x s ≤ residual p J b m := by
  let L := liftIndices (labels J)
  let A (o : Ω × Bool) := seen ι (slots S o.1)
  let B (o : Ω × Bool) : Index ι (Place S) → ℝ := Sum.elim (row (b o.1) o.2) 0
  let mass (o : Ω × Bool) := p o.1
  obtain ⟨W, _, ⟨m, hm, rfl⟩, bound⟩ := exists_weights_le_linearResidual
    (p := mass) (fun o => hp o.1) (S := noisyCovariance L '' momentSet D fixed)
    ((momentSet_nonempty ne).image _)
    ((convex_momentSet cD).is_linear_image (isLinearMap_noisyCovariance L))
    ((compact_momentSet kD).image (continuous_noisyCovariance L))
    (by rintro _ ⟨m, hm, rfl⟩; exact posSemidef_noisyCovariance L hm.1) A B
  let W' (ω : Ω) (d : Bool) := W (ω, d)
  refine ⟨fun ω => project (restrictRows (slots S ω) (W' ω)), m, hm, fun x s hs le eq => ?_⟩
  have ub := bound _ ⟨_, populationMoments_mem hs le eq, rfl⟩
  simp only [weightingForm, expectation, Fintype.sum_prod_type, mass] at ub
  refine le_trans ?_ (ub.trans_eq ?_)
  · refine sum_le_sum fun ω _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (projected_loss_le (labels J) (slots S ω) (b ω) (W' ω) x s le) (hp ω)
  · unfold residual expectation
    exact sum_congr rfl fun ω _ => by rw [← mul_sum]

end ComplexDesign

end WeightedMeans.Statistics.Estimation
