module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Trace regression for an arbitrary finite quantizer

Only the sum of the matching-coordinate correlations is needed. In
particular a finite list of unit vectors need satisfy no rotational symmetry.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace GaussianRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {M : Matrix ι ι ℝ}

/-- The random population presented to the method. -/
def rounded (M : Matrix ι ι ℝ) (q : Quantizer k) (g : Table ι k) (i : ι) : Score k :=
  q.row (M i i) fun t => g (i, t)

omit [Fintype ι] [DecidableEq ι] in
theorem rounded_sq (hM : M.PosSemidef) (q : Quantizer k) (g : Table ι k) (i : ι) :
    ‖rounded M q g i‖ ^ 2 = M i i :=
  q.row_sq hM.diag_nonneg _

variable {S : Type*} [Fintype S]

theorem mem_method (M : Matrix ι ι ℝ) (q : Quantizer k) (e : S → ι)
    (Q : (S → Score k) → ℝ) :
    MemLp (fun g => Q fun j => rounded M q g (e j)) 2 (law M k) := by
  obtain ⟨meas, B, hB⟩ := q.method (fun j => M (e j) (e j)) Q
  let obs (g : Table ι k) (j : S) (t : Fin k) := g (e j, t)
  have hobs : Measurable obs := by unfold obs; fun_prop
  exact .of_bound (meas.comp hobs).aestronglyMeasurable B (.of_forall fun g => hB (obs g))

theorem mem_rounded (M : Matrix ι ι ℝ) (q : Quantizer k) (i : ι) (t : Fin k) :
    MemLp (fun g => rounded M q g i t) 2 (law M k) :=
  mem_method M q (fun _ : Unit => i) fun y => y () t

/-- A residual orthogonal to selected units has zero correlation with every
function of their rounded rows, including functions that mix coordinates. -/
theorem orthogonal (hM : M.PosSemidef) (q : Quantizer k) (e : S → ι)
    (Q : (S → Score k) → ℝ) (v : ι → ℝ) (hv : ∀ j, (M *ᵥ v) (e j) = 0) (t : Fin k) :
    ∫ g, Q (fun j => rounded M q g (e j)) * combination v t g ∂law M k = 0 := by
  let obs (g : Table ι k) (j : S × Fin k) := g (e j.1, j.2)
  have normal : HasGaussianLaw
      (fun g => (obs g, fun _ : Unit => combination v t g)) (law M k) := by
    have h := (joint M k).map_fun ((ContinuousLinearMap.pi fun j : S × Fin k =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin k => ℝ) (e j.1, j.2)).prod
        (ContinuousLinearMap.pi fun _ : Unit =>
          ∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι × Fin k => ℝ) (i, t)))
    convert h using 2
    ext j
    · rfl
    · simp [combination]
  have ind : IndepFun obs (fun g (_ : Unit) => combination v t g) (law M k) := by
    refine normal.indepFun_of_covariance_eval fun j _ => ?_
    exact (covariance_combination hM (e j.1) v j.2 t).trans (by rw [hv, zero_mul])
  have hm := (q.method (fun j => M (e j) (e j)) Q).1.comp
    (show Measurable (fun x : S × Fin k → ℝ => fun j t => x (j, t)) by fun_prop)
  have h := (ind.comp hm (measurable_pi_apply (X := fun _ : Unit => ℝ) ()))
    |>.integral_fun_mul_eq_mul_integral
      (mem_method M q e Q).aestronglyMeasurable (mem_combination M v t).aestronglyMeasurable
  have hc : ∫ g, combination v t g ∂law M k = 0 := by
    unfold combination
    rw [integral_finsetSum _ fun i _ => ((mem M i t).const_mul (v i)).integrable one_le_two]
    simp [integral_const_mul, centered]
  simp only [Function.comp_def] at h
  exact h.trans (by rw [hc, mul_zero])

/-- The joint Gaussian calculation on a single row. -/
theorem one_coordinate (hM : M.PosSemidef) (q : Quantizer k) (i : ι) (v : ι → ℝ)
    (t : Fin k) (a : ℝ) (ha : M i i * a = (M *ᵥ v) i) :
    ∫ g, rounded M q g i t * combination v t g ∂law M k =
      a * ∫ g, rounded M q g i t * g (i, t) ∂law M k := by
  let u := v - Pi.single i a
  have hu : (M *ᵥ u) i = 0 := by
    simp [u, mulVec_sub, mulVec_single]
    linarith
  have h := orthogonal hM q (fun _ : Unit => i) (fun y => y () t) u (fun _ => hu) t
  have diff (g : Table ι k) : rounded M q g i t * combination u t g =
      rounded M q g i t * combination v t g - a * (rounded M q g i t * g (i, t)) := by
    simp only [combination, u, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    simp [Pi.single_apply]
    ring
  simp only [diff] at h
  have h₁ : Integrable (fun g => rounded M q g i t * combination v t g) (law M k) :=
    (mem_rounded M q i t).integrable_mul (mem_combination M v t)
  have h₂ : Integrable (fun g => rounded M q g i t * g (i, t)) (law M k) :=
    (mem_rounded M q i t).integrable_mul (mem M i t)
  rw [integral_sub h₁ (h₂.const_mul a), integral_const_mul] at h
  exact sub_eq_zero.mp h


/-- The trace of the row's own cross moment before regression. -/
theorem trace_self (hM : M.PosSemidef) (q : Quantizer k) (i : ι) :
    ∑ t, ∫ g, rounded M q g i t * g (i, t) ∂law M k = M i i * q.factor := by
  rcases hM.diag_nonneg (i := i) |>.eq_or_lt with hz | hi
  · simp [rounded, Quantizer.row, ← hz]
  let Z (g : Table ι k) : Score k := WithLp.toLp 2 fun t => g (i, t) / √(M i i)
  have normal : (law M k).map Z = stdGaussian (Score k) := standard hM k hi
  have hq : ∫ g, ⟪q.choose (Z g), Z g⟫ ∂law M k = q.factor := by
    have hz : Measurable Z := by unfold Z; fun_prop
    rw [Quantizer.factor, ← normal, integral_map hz.aemeasurable]
    exact (normal.symm ▸ q.integrable).aestronglyMeasurable
  have hint (t : Fin k) : Integrable (fun g => rounded M q g i t * g (i, t)) (law M k) :=
    (mem_rounded M q i t).integrable_mul (mem M i t)
  rw [← hq, ← integral_const_mul,
    ← integral_finsetSum _ fun t _ => hint t]
  congr 1
  funext g
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (√(M i i) * q.choose (Z g) t) * g (i, t) =
    M i i * (g (i, t) / √(M i i) * q.choose (Z g) t)
  have : 0 < √(M i i) := by positivity
  field_simp
  rw [sq_sqrt hi.le]
  ring

/-- Trace regression remains true for a zero-variance row. The normal
equation at this singleton forces its cross moment to vanish. -/
theorem trace (hM : M.PosSemidef) (q : Quantizer k) (i : ι) (v : ι → ℝ) :
    ∑ t, ∫ g, rounded M q g i t * combination v t g ∂law M k =
      q.factor * (M *ᵥ v) i := by
  obtain ⟨w, hw⟩ := exists_normal_equations hM {i} v
  have ha : M i i * w i = (M *ᵥ v) i := by
    have he := hw i (by simp)
    rw [mulVec_sub, Pi.sub_apply, mulVec, dotProduct_comm, indicator_dotProduct] at he
    simpa [mul_comm] using sub_eq_zero.mp he
  simp_rw [fun t => one_coordinate hM q i v t (w i) ha]
  rw [← Finset.mul_sum, trace_self hM, ← ha]
  ring

end GaussianRows

end WeightedMeans.Statistics.Estimation.EuclideanMean
