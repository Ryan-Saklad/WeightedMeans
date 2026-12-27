module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanRegression
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanGram

@[expose] public section

/-! # A Gaussian lower bound against arbitrary methods

At a prescribed covariance, least-squares residuals test each draw's error
against every possible method. The rounding argument works with singular
covariances and with estimators having no measurability assumption.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

private theorem test_scalar {α : Type*} [MeasurableSpace α] {P : Measure α}
    {D h : α → ℝ} (hD : MemLp D 2 P) (hh : MemLp h 2 P) (c : ℝ) :
    2 * c * ∫ z, D z * h z ∂P - c ^ 2 * ∫ z, h z ^ 2 ∂P ≤ ∫ z, D z ^ 2 ∂P := by
  have a : Integrable (fun z => D z ^ 2) P := hD.integrable_sq
  have b : Integrable (fun z => 2 * c * (D z * h z)) P := (hD.integrable_mul hh).const_mul _
  have d : Integrable (fun z => c ^ 2 * h z ^ 2) P := hh.integrable_sq.const_mul _
  have ab : Integrable (fun z => D z ^ 2 - 2 * c * (D z * h z)) P := a.sub b
  have h₁ : 0 ≤ ∫ z, (D z - c * h z) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h₂ : ∫ z, (D z - c * h z) ^ 2 ∂P =
      ∫ z, D z ^ 2 ∂P - 2 * c * ∫ z, D z * h z ∂P + c ^ 2 * ∫ z, h z ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub a b, ← integral_add ab d]
    congr 1
    funext z
    ring
  linarith

private theorem test_vector {α : Type*} [MeasurableSpace α] {P : Measure α} {k : ℕ}
    (hk : 0 < k) (D : α → Score k) (h : Fin k → α → ℝ) (f L : ℝ)
    (hD : ∀ t, MemLp (fun z => D z t) 2 P) (hh : ∀ t, MemLp (h t) 2 P)
    (hv : ∀ t, ∫ z, h t z ^ 2 ∂P = L)
    (hm : ∑ t, ∫ z, D z t * h t z ∂P = f * L) :
    Integrable (fun z => ‖D z‖ ^ 2) P ∧ f ^ 2 / k * L ≤ ∫ z, ‖D z‖ ^ 2 ∂P := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hsq (t : Fin k) : Integrable (fun z => D z t ^ 2) P := (hD t).integrable_sq
  refine ⟨integrable_finsetSum _ fun t _ => hsq t, ?_⟩
  rw [integral_finsetSum _ fun t _ => hsq t]
  refine le_trans ?_ (Finset.sum_le_sum (fun t _ => test_scalar (hD t) (hh t) (f / k)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 0 < (k : ℝ) := by positivity
  apply le_of_eq
  field_simp
  ring

namespace GaussianRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {M : Matrix ι ι ℝ}

/-- The lower bound for one observed subset. -/
theorem draw (hk : 0 < k) (hM : M.PosSemidef) (q : Quantizer k)
    (A : Finset ι) (b : ι → ℝ) (Q : (A → Score k) → Score k) :
    Integrable (fun g => ‖Q (fun j => rounded M q g j) -
      ∑ i, b i • rounded M q g i‖ ^ 2) (law M k) ∧
    q.factor ^ 2 / k * linearResidual M A b ≤
      ∫ g, ‖Q (fun j => rounded M q g j) - ∑ i, b i • rounded M q g i‖ ^ 2 ∂law M k := by
  obtain ⟨w, hw⟩ := exists_normal_equations hM A b
  let v := (A : Set ι).indicator w - b
  let Y (g : Table ι k) := Q (fun j => rounded M q g j)
  let T (g : Table ι k) := ∑ i, b i • rounded M q g i
  have my (t : Fin k) : MemLp (fun g => Y g t) 2 (law M k) :=
    mem_method M q (fun j : A => j.1) (fun y => Q y t)
  have mt (t : Fin k) : MemLp (fun g => T g t) 2 (law M k) :=
    mem_method M q id (fun y => (∑ i, b i • y i) t)
  have test (t : Fin k) : ∫ g, (Y g - T g) t * combination v t g ∂law M k =
      -(∑ i, b i * ∫ g, rounded M q g i t * combination v t g ∂law M k) := by
    have h₁ : Integrable (fun g => Y g t * combination v t g) (law M k) :=
      (my t).integrable_mul (mem_combination M v t)
    have h₂ : Integrable (fun g => T g t * combination v t g) (law M k) :=
      (mt t).integrable_mul (mem_combination M v t)
    have hz : ∫ g, Y g t * combination v t g ∂law M k = 0 :=
      orthogonal hM q (fun j : A => j.1) (fun y => Q y t) v (fun j => hw j.1 j.2) t
    simp_rw [PiLp.sub_apply, sub_mul]
    rw [integral_sub h₁ h₂, hz, zero_sub]
    simp only [T, coord_sum, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun i _ =>
        ((mem_rounded M q i t).integrable_mul (mem_combination M v t)).const_mul (b i)
  refine test_vector hk (fun g => Y g - T g) (combination v) q.factor (linearResidual M A b)
    (fun t => (my t).sub (mt t)) (mem_combination M v)
    (fun t => (variance hM v t).trans (linearResidual_eq hM hw).symm) ?_
  simp_rw [test]
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, trace hM]
  rw [linearResidual_eq_neg hM hw]
  change -(∑ i, b i * (q.factor * (M *ᵥ v) i)) = q.factor * -(b ⬝ᵥ M *ᵥ v)
  simp only [mul_neg, dotProduct, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end GaussianRows

open GaussianRows Filter Topology

/-- **Covariance bound for every method on a fixed product of spheres.** -/
theorem fixedCovarianceBound : FixedCovarianceBound.{u, v} := by
  classical
  intro Ω ι _ _ p A b hp M hM k hk Q R hR
  have lower (q : Quantizer k) :
      q.factor ^ 2 / k * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤ R := by
    have one (ω : Ω) := draw hk hM q (A ω) (b ω) (Q ω)
    have int : Integrable (fun g => error k p A b Q (rounded M q g)) (law M k) :=
      integrable_finsetSum _ fun ω _ => (one ω).1.const_mul (p ω)
    obtain ⟨g, hg⟩ := exists_integral_le int
    refine le_trans ?_ (hg.trans (hR _ (rounded_sq hM q g)))
    simp only [error, expectation]
    rw [integral_finsetSum _ fun ω _ => (one ω).1.const_mul (p ω), Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [integral_const_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (one ω).2 (hp.nonneg ω)
  obtain ⟨q, hq⟩ := Quantizer.exists_sequence hk
  exact le_of_tendsto (((hq.pow 2).div_const (k : ℝ)).mul_const
    (expectation p fun ω => linearResidual M (A ω) (b ω))) (Eventually.of_forall fun n => lower (q n))

end WeightedMeans.Statistics.Estimation.EuclideanMean
