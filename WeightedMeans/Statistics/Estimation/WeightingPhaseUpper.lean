module

public import WeightedMeans.Statistics.Estimation.WeightingPhaseEnvelope
public import WeightedMeans.Statistics.Estimation.WeightingPhaseFloor
import Mathlib.Tactic

@[expose] public section

/-! # Complex weighting is within four over pi

The covariance minimax argument supplies one set of weights before the
competing estimator is chosen. Every such estimator can be tested on finite
regular polygons of increasing size. Taking a limit of the scalar constants
suffices. This avoids any measurability or continuity requirement on the
estimator and does not require a worst population to attain its risk.

For noisy observations, each adversarial law uses a fresh Gaussian
perturbation before rounding. The target uses the actual means of these
laws. The same argument treats exact observations by setting the fresh
variance to zero.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Finset Filter Real
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision

universe u v w

namespace ComplexDesign

variable {Ω ι : Type*} {S : Ω → Type*} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
  {p : Ω → ℝ} {D : Set (ι → ℝ)} {fixed : Prop} {m : Moments ι}

/-- A fixed population is exactly a vector of point-mass laws. -/
theorem outcome_dirac (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (Q : ComplexMethod S) (x : ι → ℂ) :
    complexOutcomeError p J b Q (fun i => Measure.dirac (x i)) = complexSamplingError p J b Q x := by
  simp only [complexOutcomeError, complexSamplingError, pi_dirac_eq, integral_dirac]

variable [DecidableEq ι] [DecidableEq (Place S)]

/-- For any number of polygon sides, one fixed latent population witnesses
the finite-factor bound simultaneously for all the draws in expectation. -/
theorem exists_hard_phase (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℂ) (hm : m ∈ momentSet D fixed) (Q : ComplexMethod S)
    {n : ℕ} (hn : 1 < n) :
    ∃ g : ι × Bool → ℝ, polygonFactor n ^ 2 * residual p J b m ≤
      complexOutcomeError p J b Q (phaseLaw n m g) := by
  have draw (ω : Ω) := draw_floor hm hn (labels J)
    (e := slots S ω) (slots S ω).injective (A := seen ι (slots S ω))
    (mem_seen (slots S ω)) (b ω) (Q ω)
  have int : Integrable (fun g : EuclideanSpace ℝ (ι × Bool) =>
      complexOutcomeError p J b Q (phaseLaw n m g)) (multivariateGaussian 0 m.1) :=
    integrable_finsetSum _ fun ω _ => (draw ω).1.const_mul (p ω)
  obtain ⟨g, hg⟩ := exists_integral_le int
  refine ⟨g, le_trans ?_ hg⟩
  simp only [residual, complexOutcomeError, expectation]
  refine le_trans ?_ (integral_finsetSum univ fun ω _ => (draw ω).1.const_mul (p ω)).symm.le
  rw [Finset.mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [integral_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (draw ω).2 (hp ω)

/-- Only the numerical constants pass to the limit. -/
theorem residual_le (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℂ) (hm : m ∈ momentSet D fixed) (Q : ComplexMethod S) (R : ℝ)
    (h : ∀ n : ℕ, 1 < n → ∀ g, complexOutcomeError p J b Q (phaseLaw n m g) ≤ R) :
    residual p J b m ≤ 4 / π * R := by
  have le : π / 4 * residual p J b m ≤ R := by
    refine le_of_tendsto (tendsto_polygonFactor_sq.mul_const _) ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    obtain ⟨g, hg⟩ := exists_hard_phase hp J b hm Q hn
    exact hg.trans (h n hn g)
  calc
    residual p J b m = 4 / π * (π / 4 * residual p J b m) := by field_simp
    _ ≤ 4 / π * R := mul_le_mul_of_nonneg_left le (by positivity)

omit [DecidableEq ι] [DecidableEq (Place S)] in
/-- Unnormalized version for exact data. Zero mass and empty designs are allowed. -/
theorem exact_of_nonneg (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (cD : Convex ℝ D) (kD : IsCompact D) (ne : (complexSquaresIn D).Nonempty) :
    ∃ w : (ω : Ω) → S ω → ℂ, ∀ (Q : ComplexMethod S) (R : ℝ), (∀ x ∈ complexSquaresIn D,
      complexSamplingError p J b Q x ≤ R) → ∀ x ∈ complexSquaresIn D,
        complexSamplingError p J b (complexWeighting w) x ≤ 4 / π * R := by
  classical
  obtain ⟨w, m, hm, bound⟩ := exists_envelope_le_residual hp J b cD kD ne True
  refine ⟨w, fun Q R h x hx => ?_⟩
  rw [← envelope_fixed]
  refine (bound x _ hx (fun _ => le_rfl) (fun _ _ => rfl)).trans
    (residual_le hp J b hm Q R fun n hn g => ?_)
  obtain ⟨y, hy, heq⟩ := phaseLaw_fixed hm trivial (by omega : 0 < n) g
  rw [heq, outcome_dirac]
  exact h y hy

omit [DecidableEq ι] [DecidableEq (Place S)] in
/-- Unnormalized version for independent outcomes, including the zero loss. -/
theorem outcomes_of_nonneg (hp : 0 ≤ p) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ)
    (cD : Convex ℝ D) (kD : IsCompact D) (ne : (complexSquaresIn D).Nonempty) :
    ∃ w : (ω : Ω) → S ω → ℂ, ∀ (Q : ComplexMethod S) (R : ℝ), (∀ P ∈ finiteCircleLaws D,
      complexOutcomeError p J b Q P ≤ R) → ∀ P ∈ complexOutcomeLaws D,
        complexOutcomeError p J b (complexWeighting w) P ≤ 4 / π * R := by
  classical
  obtain ⟨w, m, hm, bound⟩ := exists_envelope_le_residual hp J b cD kD ne False
  refine ⟨w, fun Q R h P hP => ?_⟩
  obtain ⟨s, hs, hP⟩ := hP
  obtain ⟨le, cost⟩ := outcome_le_envelope hp J b w hP
  refine cost.trans ((bound (means P) s hs le False.elim).trans
    (residual_le hp J b hm Q R fun n hn g => ?_))
  exact h _ (phaseLaw_mem hm (by omega : 0 < n) g)

end ComplexDesign

open ComplexDesign

/-- Uniform complex-linear comparison for exact observations, allowing repeated
indices and arbitrary draw-dependent complex targets. -/
theorem complexWeightingWithinFourDivPi : ComplexWeightingWithinFourDivPi.{u, v, w} := by
  classical
  intro Ω ι S _ _ _ p J b D hp cD kD ne
  exact exact_of_nonneg hp.nonneg J b cD kD ne

/-- Uniform comparison for independent outcomes with bounded second moments.
The estimator is tested only on finite subsets of circles. -/
theorem complexWeightingOutcomesWithinFourDivPi :
    ComplexWeightingOutcomesWithinFourDivPi.{u, v, w} := by
  classical
  intro Ω ι S _ _ _ p J b D hp cD kD ne
  exact outcomes_of_nonneg hp.nonneg J b cD kD ne

end WeightedMeans.Statistics.Estimation
