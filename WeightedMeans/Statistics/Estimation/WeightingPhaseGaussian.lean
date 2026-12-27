module

public import WeightedMeans.Statistics.Estimation.WeightingFloor
public import WeightedMeans.Statistics.Estimation.WeightingPolygon
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic

@[expose] public section

/-! # Regression of a finite phase against Gaussian coordinates

The signed-projection representation of a regular polygon reduces the planar
calculation to the one-dimensional Gaussian sign identity. Joint Gaussianity
with arbitrary other coordinates suffices. Only the selected pair needs equal
variances and zero covariance.

The constants agree with Lemma 2 of So, Zhang and Ye (2007), *On
approximating complex quadratic optimization problems via semidefinite
programming*, with `2 * n` roots of unity.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open MeasureTheory ProbabilityTheory Real Finset
open WeightedMeans.Foundations.Probability

namespace Polygon

variable {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] {P : Measure Ω}
  {G : κ → Ω → ℝ} {s : ℝ} {j : Bool → κ}

def signedProjection (u : ℂ) (x : Bool → ℝ) : ℝ :=
  if 0 ≤ planeProjection u x then 1 else -1

theorem measurable_signedProjection (u : ℂ) : Measurable (signedProjection u) := by
  unfold signedProjection planeProjection
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const

theorem memLp_signedProjection [IsFiniteMeasure P] (u : ℂ) {X : Ω → Bool → ℝ}
    (hX : Measurable X) : MemLp (fun ω => signedProjection u (X ω)) 2 P := by
  refine .of_bound ((measurable_signedProjection u).comp hX).aestronglyMeasurable 1
    (.of_forall fun ω => ?_)
  unfold signedProjection
  split_ifs <;> simp

private theorem integral_signed_mul (law : HasGaussianLaw (fun ω k => G k ω) P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hvar : ∀ d, cov[G (j d), G (j d); P] = s)
    (hort : cov[G (j false), G (j true); P] = 0) (u : ℂ) (hu : ‖u‖ = 1) (k : κ) :
    √(2 * s) * ∫ ω, signedProjection u (fun d => G (j d) ω) * G k ω ∂P =
      2 / √π * planeProjection u (fun d => cov[G (j d), G k; P]) := by
  have := law.isProbabilityMeasure
  let U : Ω → ℝ := fun ω => planeProjection u fun d => G (j d) ω
  have joint : HasGaussianLaw (fun ω => (U ω, G k ω)) P :=
    law.map_fun ((u.re • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (j false) +
      u.im • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (j true)).prod
        (ContinuousLinearMap.proj k))
  have hX := ((law.eval (j false)).memLp_two).const_mul u.re
  have hY := ((law.eval (j true)).memLp_two).const_mul u.im
  have split {V : Ω → ℝ} (mem : MemLp V 2 P) :
      cov[U, V; P] = planeProjection u (fun d => cov[G (j d), V; P]) := by
    exact (covariance_add_left hX hY mem).trans
      (congrArg₂ (· + ·) (covariance_const_mul_left u.re) (covariance_const_mul_left u.im))
  have zero : ∫ ω, U ω ∂P = 0 := by
    unfold U planeProjection
    rw [integral_add (hX.integrable one_le_two) (hY.integrable one_le_two)]
    simp [integral_const_mul, h0]
  have variance : Var[U; P] = s := by
    have hU : MemLp U 2 P := hX.add hY
    have hx : cov[G (j false), U; P] = u.re * s := by
      rw [covariance_comm, split (law.eval _).memLp_two]
      simp [planeProjection, hvar, covariance_comm (G (j true)) (G (j false)), hort]
    have hy : cov[G (j true), U; P] = u.im * s := by
      rw [covariance_comm, split (law.eval _).memLp_two]
      simp [planeProjection, hvar, hort]
    rw [← covariance_self hU.aestronglyMeasurable.aemeasurable, split hU, planeProjection, hx, hy,
      ← mul_assoc, ← mul_assoc, ← add_mul, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu]
    ring
  have key := sqrt_variance_mul_integral_sign_mul joint zero (h0 k)
  rw [variance, split (law.eval _).memLp_two] at key
  change √(2 * s) * ∫ ω, (if 0 ≤ U ω then 1 else -1) * G k ω ∂P = _
  rw [sqrt_mul zero_le_two, mul_assoc, key, sqrt_div zero_le_two, ← mul_assoc, ← mul_div_assoc,
    ← sq, sq_sqrt zero_le_two]

/-- Each rounded component has the same Gaussian cross-moments as the corresponding
original component times a scalar. This also applies at zero variance. -/
theorem integral_phase_mul {n : ℕ} (hn : 1 < n) (law : HasGaussianLaw (fun ω k => G k ω) P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hvar : ∀ d, cov[G (j d), G (j d); P] = s)
    (hort : cov[G (j false), G (j true); P] = 0) (d : Bool) (k : κ) :
    ∫ ω, complexPart (↑(√(2 * s)) * polygonPhase n (fun c => G (j c) ω)) d * G k ω ∂P =
      polygonFactor n * cov[G (j d), G k; P] := by
  have := law.isProbabilityMeasure
  let X : Ω → Bool → ℝ := fun ω c => G (j c) ω
  let u (l : ℕ) := polygonRoot n ^ l
  have decomp (x : Bool → ℝ) :
      complexPart (↑(√(2 * s)) * polygonPhase n x) d =
        polygonScale n * ∑ l ∈ range n, complexPart (u l) d * (√(2 * s) * signedProjection (u l) x) := by
    cases d <;> simp only [polygonPhase, complexPart, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Bool.false_eq_true,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add, sub_zero, signedProjection, u,
      Finset.mul_sum] <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> ring
  have hX : AEMeasurable X P := AEMeasurable.of_eval fun c => (law.eval (j c)).aemeasurable
  have int (l : ℕ) : Integrable
      (fun ω => complexPart (u l) d * (√(2 * s) * (signedProjection (u l) (X ω) * G k ω))) P := by
    have mem : MemLp (fun ω => signedProjection (u l) (X ω)) 2 P := by
      refine .of_bound (((measurable_signedProjection _).comp_aemeasurable
        hX).aestronglyMeasurable) 1 (.of_forall fun ω => ?_)
      unfold signedProjection
      split_ifs <;> simp
    exact ((mem.integrable_mul (law.eval k).memLp_two).const_mul _).const_mul _
  change ∫ ω, complexPart (↑(√(2 * s)) * polygonPhase n (X ω)) d * G k ω ∂P = _
  simp_rw [decomp, mul_assoc (polygonScale n), Finset.sum_mul,
    mul_assoc (complexPart _ d), mul_assoc (√(2 * s))]
  rw [integral_const_mul, integral_finsetSum _ fun l _ => int l]
  have part (l : ℕ) :
      √(2 * s) * ∫ ω, signedProjection (u l) (X ω) * G k ω ∂P =
        2 / √π * planeProjection (u l) (fun t => cov[G (j t), G k; P]) :=
    integral_signed_mul law h0 hvar hort (u l) (Polygon.norm_pow _ _) k
  simp_rw [integral_const_mul, part, mul_left_comm (complexPart _ d) (2 / √π), ← Finset.mul_sum]
  unfold u
  rw [project_sum hn, polygonFactor]
  ring

end Polygon

end WeightedMeans.Statistics.Estimation
