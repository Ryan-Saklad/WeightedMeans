module

public import WeightedMeans.Foundations.Probability.UniformTags
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanOutcomeUpperStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanUpper
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes

@[expose] public section

/-! # Independent empirical draws as exact observations of copies

One random tag per observation slot gives an exact design on a larger
population. Ignoring the tags recovers the original estimator's risk,
including on draws where tags coincide. The tag calculation uses finite
supports and imposes no measurability on the estimator.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace Replication

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} {k n : ℕ}

/-- Site `i` receives the uniform empirical law of its `n` copies. -/
def empirical [NeZero n] (x : ι × Fin n → Score k) (i : ι) : Measure (Score k) :=
  (toMeasure (uniformVec (Fin n)) isProbVec_uniformVec).map (fun r => x (i, r))

variable [NeZero n]

instance empirical_probability (x : ι × Fin n → Score k) (i : ι) :
    IsProbabilityMeasure (empirical x i) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance

theorem empirical_mem {d : ι → ℝ} {D : Set (ι → ℝ)} (hd : d ∈ D)
    (x : ι × Fin n → Score k) (hx : ∀ z, ‖x z‖ ^ 2 = d z.1) :
    empirical x ∈ finiteSphereLaws k D := by
  refine ⟨d, hd, fun i => ⟨inferInstance, Set.range (fun r => x (i, r)),
    Set.finite_range _, ?_, ?_⟩⟩
  · rw [empirical, Measure.map_apply Measurable.of_discrete (Set.finite_range _).measurableSet,
      Set.preimage_range, measure_univ]
  · rintro _ ⟨r, rfl⟩
    exact hx (i, r)

theorem empirical_mean (x : ι × Fin n → Score k) (i : ι) :
    means k (empirical x) i = ∑ r : Fin n, (1 / (n : ℝ)) • x (i, r) := by
  rw [means, empirical, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_fintype .of_finite]
  simp

theorem empirical_integral {L : Type*} [Fintype L] [DecidableEq L] (J : L → ι)
    (x : ι × Fin n → Score k) (F : (L → Score k) → ℝ) :
    ∫ y, F y ∂Measure.pi (fun l => empirical x (J l)) =
      expectation (uniformVec (L → Fin n)) fun a => F fun l => x (J l, a l) := by
  let μ := toMeasure (uniformVec (Fin n)) isProbVec_uniformVec
  let φ (a : L → Fin n) (l : L) := x (J l, a l)
  have meas : Measurable φ := Measurable.of_discrete
  have eq : (Measure.pi (fun _ : L => μ)).map φ = Measure.pi fun l => empirical x (J l) := by
    exact Measure.pi_map_pi (μ := fun _ => μ) (f := fun l r => x (J l, r))
      (fun _ => Measurable.of_discrete.aemeasurable)
  rw [← eq, integral_map meas.aemeasurable
    (aestronglyMeasurable_map_of_finite_range meas (Set.finite_range _) F),
    integral_fintype .of_finite]
  simp only [μ, measureReal_uniform_tags, smul_eq_mul, expectation, φ]

/-- The original draw plus one independent tag for each slot in that draw. -/
abbrev Draw (S : Ω → Type w) (n : ℕ) := Σ ω, S ω → Fin n

variable [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [∀ ω, DecidableEq (S ω)]

/-- Probability of the enlarged draw. -/
def mass (S : Ω → Type w) [∀ ω, Fintype (S ω)] [∀ ω, DecidableEq (S ω)]
    (n : ℕ) (p : Ω → ℝ) (a : Draw S n) : ℝ :=
  p a.1 * uniformVec (S a.1 → Fin n) a.2

theorem isProbVec_mass {p : Ω → ℝ} (hp : IsProbVec p) :
    IsProbVec (mass S n p) := by
  refine ⟨fun a => mul_nonneg (hp.nonneg _) (uniformVec_pos _).le, ?_⟩
  have h (ω : Ω) : ∑ a : S ω → Fin n, uniformVec _ a = 1 :=
    isProbVec_uniformVec.sum_eq_one
  rw [Fintype.sum_sigma]
  simp only [mass, ← Finset.mul_sum, h, mul_one, hp.sum_eq_one]

/-- Averaging over all copies of each unit gives the target at the means. -/
def target (b : ι → ℝ) (z : ι × Fin n) : ℝ := b z.1 / n

theorem target_sum (b : ι → ℝ) (x : ι × Fin n → Score k) :
    ∑ z, target b z • x z = ∑ i, b i • means k (empirical x) i := by
  rw [Fintype.sum_prod_type]
  simp only [empirical_mean, Finset.smul_sum, smul_smul, mul_one_div, target]

variable [DecidableEq ι]

/-- If the same copy is requested twice, its vector is supplied twice to
the method while it occupies just one position in the revealed subset. -/
def observed {L : Type*} [Fintype L] (J : L → ι) (a : L → Fin n) : Finset (ι × Fin n) :=
  Finset.univ.image fun l => (J l, a l)

omit [NeZero n] [Fintype ι] in
theorem mem_observed {L : Type*} [Fintype L] (J : L → ι) (a : L → Fin n) (l : L) :
    (J l, a l) ∈ observed J a :=
  Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩

def liftMethod (J : (ω : Ω) → S ω → ι) (Q : Method k S) :
    Method k (fun a : Draw S n => ↥(observed (J a.1) a.2)) :=
  fun a y => Q a.1 fun l => y ⟨_, mem_observed (J a.1) a.2 l⟩

/-- The exact enlarged experiment has precisely the risk on empirical laws. -/
theorem error_eq (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (Q : Method k S) (x : ι × Fin n → Score k) :
    error k (mass S n p) (fun a => observed (J a.1) a.2) (fun a => target (b a.1))
      (liftMethod J Q) x = outcomeError k p J b Q (empirical x) := by
  simp only [error, outcomeError, expectation, Fintype.sum_sigma, mass, liftMethod, target_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [empirical_integral]
  simp [expectation, Finset.mul_sum, mul_assoc]

end Replication

end WeightedMeans.Statistics.Estimation.EuclideanMean
