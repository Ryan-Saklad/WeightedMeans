module

public import WeightedMeans.Statistics.Estimation.WeightingPhaseGaussian
public import WeightedMeans.Statistics.Estimation.WeightingPhaseMoments
public import WeightedMeans.Foundations.Probability.ProductBlocks
public import WeightedMeans.Statistics.Estimation.WeightingComplexComponents
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

@[expose] public section

/-! # Finite adversarial laws on circles

The latent Gaussian population is fixed before the draw. An observation
receives its own independent Gaussian noise before rounding to a vertex of
a regular polygon. Its conditional mean is the population mean used in
the target. In particular no regularity of a method is needed, even when
the conditional means vary continuously with the latent population.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Real Finset
open WeightedMeans.Foundations.Probability

namespace ComplexDesign

variable {ι Λ S : Type*} {D : Set (ι → ℝ)} {fixed : Prop} {m : Moments ι} {n : ℕ}

/-- Rounding at the length appropriate to a real component of variance `s`. -/
def vertex (n : ℕ) (s : ℝ) (x : Bool → ℝ) : ℂ := ↑(√(2 * s)) * polygonPhase n x

theorem measurable_vertex (n : ℕ) (s : ℝ) : Measurable (vertex n s) := by
  unfold vertex polygonPhase
  refine measurable_const.mul (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.mul ?_))
  exact Complex.continuous_ofReal.measurable.comp (Polygon.measurable_signedProjection _)

theorem norm_vertex (hn : 0 < n) (s : ℝ) (x : Bool → ℝ) :
    ‖vertex n s x‖ = √(2 * s) := by
  rw [vertex, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    norm_polygonPhase hn, mul_one]

theorem finite_vertex (n : ℕ) (s : ℝ) : (Set.range (vertex n s)).Finite := by
  let f (σ : Fin n → Bool) := (↑(√(2 * s)) : ℂ) * (↑(polygonScale n) *
    ∑ k : Fin n, polygonRoot n ^ (k : ℕ) * ↑(if σ k then (1 : ℝ) else -1))
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun k => decide (0 ≤ planeProjection (polygonRoot n ^ (k : ℕ)) x), ?_⟩
  simp [f, vertex, polygonPhase, ← Fin.sum_univ_eq_sum_range]

/-- Add independent noise to the two components and return one observation. -/
def phaseDraw (n : ℕ) (m : Moments ι) (g : ι × Bool → ℝ) (i : ι) (z : Bool → ℝ) : ℂ :=
  vertex n (m.2 (i, false)) fun d => g (i, d) + z d

/-- The law of an observation conditional on the whole latent population. -/
def phaseLaw (n : ℕ) (m : Moments ι) (g : ι × Bool → ℝ) (i : ι) : Measure ℂ :=
  (Measure.pi fun d => noise m (i, d)).map (phaseDraw n m g i)

theorem measurable_phaseDraw (g : ι × Bool → ℝ) (i : ι) :
    Measurable (phaseDraw n m g i) :=
  (measurable_vertex _ _).comp (.of_eval fun d => measurable_const.add (measurable_pi_apply d))

instance phaseLaw_isProbabilityMeasure (g : ι × Bool → ℝ) (i : ι) :
    IsProbabilityMeasure (phaseLaw n m g i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_phaseDraw g i).aemeasurable).2 inferInstance

theorem phaseLaw_mem (hm : m ∈ momentSet D fixed) (hn : 0 < n) (g : ι × Bool → ℝ) :
    phaseLaw n m g ∈ finiteCircleLaws D := by
  obtain ⟨s, hs, heq⟩ := hm.1.2.1
  refine ⟨s, hs, fun i => ⟨inferInstance, Set.range (vertex n (m.2 (i, false))),
    finite_vertex _ _, ?_, ?_⟩⟩
  · rw [phaseLaw, Measure.map_apply (measurable_phaseDraw g i) (finite_vertex _ _).measurableSet]
    have eq : (phaseDraw n m g i ⁻¹' Set.range (vertex n (m.2 (i, false)))) = Set.univ :=
      Set.eq_univ_of_forall fun z => ⟨_, rfl⟩
    rw [eq, measure_univ]
  · rintro _ ⟨x, rfl⟩
    rw [norm_vertex hn, sq_sqrt (mul_nonneg zero_le_two (radius_nonneg hm _)), ← heq]
    simp [halfRadii, mul_div_cancel₀]

theorem phaseLaw_fixed (hm : m ∈ momentSet D fixed) (hf : fixed) (hn : 0 < n)
    (g : ι × Bool → ℝ) :
    ∃ x ∈ complexSquaresIn D, phaseLaw n m g = fun i => Measure.dirac (x i) := by
  refine ⟨fun i => phaseDraw n m g i 0, ?_, ?_⟩
  · obtain ⟨s, hs, heq⟩ := hm.1.2.1
    have eq (i : ι) : ‖phaseDraw n m g i 0‖ ^ 2 = s i := by
      rw [phaseDraw, norm_vertex hn, sq_sqrt (mul_nonneg zero_le_two (radius_nonneg hm _)), ← heq]
      simp [halfRadii, mul_div_cancel₀]
    change (fun i => ‖phaseDraw n m g i 0‖ ^ 2) ∈ D
    rwa [funext eq]
  · funext i
    have hn' (k : ι × Bool) : noise m k = Measure.dirac 0 := by
      simp [noise, hm.2.2.2 hf, gaussianReal_zero_var]
    simp only [phaseLaw, hn', pi_dirac_eq, Measure.map_dirac' (measurable_phaseDraw g i)]
    rfl

/-- The joint law for an injective selection of slots is the product of the
conditional laws, even if their population indices repeat. -/
theorem integral_phaseDraw_pi [Fintype Λ] [Fintype S] (J : Λ → ι) (g : ι × Bool → ℝ)
    {e : S → Λ} (he : Function.Injective e) (F : (S → ℂ) → ℝ) :
    ∫ z, F (fun l => phaseDraw n m g (J (e l)) (fun d => z (e l, d)))
      ∂Measure.pi (fun k => noise m (liftIndices J k)) =
        ∫ y, F y ∂Measure.pi fun l => phaseLaw n m g (J (e l)) := by
  let φ (z : Λ × Bool → ℝ) (l : S) := phaseDraw n m g (J (e l)) (fun d => z (e l, d))
  have meas : Measurable φ := .of_eval fun l =>
    (measurable_phaseDraw _ _).comp (.of_eval fun d => measurable_pi_apply _)
  have fin : (Set.range φ).Finite := by
    refine (Set.Finite.pi' fun l : S => finite_vertex n (m.2 (J (e l), false))).subset ?_
    rintro _ ⟨z, rfl⟩ l
    exact ⟨_, rfl⟩
  have law : (Measure.pi (fun k => noise m (liftIndices J k))).map φ =
      Measure.pi fun l => phaseLaw n m g (J (e l)) :=
    map_pi_blocks _ he (F := fun l => phaseDraw n m g (J (e l))) (fun _ => measurable_phaseDraw _ _)
  rw [← law, integral_map meas.aemeasurable (aestronglyMeasurable_map_of_finite_range meas fin F)]

theorem mean_phaseLaw (hn : 0 < n) (g : ι × Bool → ℝ) (i : ι) (d : Bool) :
    complexPart (means (phaseLaw n m g) i) d =
      ∫ z, complexPart (phaseDraw n m g i z) d ∂Measure.pi fun c => noise m (i, c) := by
  have int : Integrable (phaseDraw n m g i) (Measure.pi fun c => noise m (i, c)) :=
    Integrable.mono' (integrable_const (√(2 * m.2 (i, false))))
      (measurable_phaseDraw g i).aestronglyMeasurable (.of_forall fun z => (norm_vertex hn _ _).le)
  have mean : means (phaseLaw n m g) i = ∫ z, phaseDraw n m g i z ∂Measure.pi fun c => noise m (i, c) :=
    integral_map (measurable_phaseDraw g i).aemeasurable aestronglyMeasurable_id
  rw [mean, integral_complexPart int]

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_draw_part (n : ℕ) (m : Moments ι) (i : ι) (d : Bool) :
    Measurable fun z : EuclideanSpace ℝ (ι × Bool) × (Bool → ℝ) =>
      complexPart (phaseDraw n m z.1 i z.2) d :=
  (measurable_complexPart d).comp ((measurable_vertex _ _).comp
    (.of_eval fun _ => Measurable.add (by fun_prop) ((measurable_pi_apply _).comp measurable_snd)))

theorem memLp_mean_phaseLaw (hn : 0 < n) (i : ι) (d : Bool) :
    MemLp (fun g : EuclideanSpace ℝ (ι × Bool) => complexPart (means (phaseLaw n m g) i) d)
      2 (multivariateGaussian 0 m.1) := by
  simp_rw [mean_phaseLaw hn]
  have meas := (measurable_draw_part n m i d).stronglyMeasurable
  refine .of_bound meas.integral_prod_right'.aestronglyMeasurable (√(2 * m.2 (i, false))) (.of_forall fun g => ?_)
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun c => noise m (i, c))
    (f := fun z => complexPart (phaseDraw n m g i z) d) (.of_forall fun z =>
      (abs_complexPart_le _ _).trans (norm_vertex hn _ _).le)
  simpa using this

/-- The conditional mean has the same correlation constant as a single observation
against each latent coordinate. The fresh noise used here is independent of all
noise used to observe the population. -/
theorem integral_mean_phaseLaw_mul (hm : m ∈ momentSet D fixed) (hn : 1 < n)
    (i : ι) (d : Bool) (j : ι × Bool) :
    ∫ g : EuclideanSpace ℝ (ι × Bool), complexPart (means (phaseLaw n m g) i) d * g j
      ∂multivariateGaussian 0 m.1 = polygonFactor n * m.1 (i, d) j := by
  let J : Bool → ι × Bool := fun c => (i, c)
  have law := hasGaussianLaw_copies (m := m) J
  have var (c : Bool) : cov[copies J (.inr c), copies J (.inr c); hidden m J] =
      m.2 (i, false) := by
    refine (covariance_copies hm.1.1 hm.1.2.2 J _ _).trans ?_
    simp [noisyCovariance, J, radius_eq hm i c]
  have orth : cov[copies J (.inr false), copies J (.inr true); hidden m J] = 0 := by
    refine (covariance_copies hm.1.1 hm.1.2.2 J _ _).trans ?_
    simp [noisyCovariance, J, hm.2.2.1]
  have cov : cov[copies J (.inr d), copies J (.inl j); hidden m J] = m.1 (i, d) j := by
    refine (covariance_copies hm.1.1 hm.1.2.2 J _ _).trans ?_
    simp [noisyCovariance, J]
  have key := Polygon.integral_phase_mul hn law (integral_copies J)
    (j := Sum.inr) var orth d (.inl j)
  rw [cov] at key
  rw [← key]
  have h0 : 0 < n := by omega
  let f (z : EuclideanSpace ℝ (ι × Bool) × (Bool → ℝ)) :=
    complexPart (phaseDraw n m z.1 i z.2) d
  have mem : MemLp f 2 (hidden m J) :=
    .of_bound (measurable_draw_part _ _ _ _).aestronglyMeasurable (√(2 * m.2 (i, false)))
      (.of_forall fun z => (abs_complexPart_le _ _).trans (norm_vertex h0 _ _).le)
  have int : Integrable (fun z => f z * z.1 j) (hidden m J) :=
    mem.integrable_mul (memLp_number J j)
  have eq (z : EuclideanSpace ℝ (ι × Bool) × (Bool → ℝ)) : copies J (.inl j) z = z.1 j := by
    simp [copies, noisePart]
  simp_rw [eq]
  change _ = ∫ z, f z * z.1 j ∂hidden m J
  unfold hidden at int ⊢
  rw [integral_prod _ int]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [mean_phaseLaw h0, integral_mul_const]
  rfl

end ComplexDesign

end WeightedMeans.Statistics.Estimation
