module

public import WeightedMeans.Foundations.Probability.GaussianSigns
public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # A floor for every method that sees a random part of unknown numbers

A random draw shows a part of the unknown numbers `x i`, and a linear function of all of them is
wanted. Take a normal vector `g` with mean zero and covariance matrix `M`, and give the numbers the
signs of `g` and the squares `M i i`. Then the mean error of every method is at least `2 / π` times
the error of the best linear prediction of the same linear function of `g`.

The reason is one variable `h`: the error of this best linear prediction. It is uncorrelated with
all `g i` that belong to seen numbers. So it is independent of them, and no method can use it. But
the covariance of `h` with the wanted number is `√(2 / π)` times the mean of `h ^ 2`.

* `exists_normal_equations`: a best linear prediction exists.
* `linearResidual_eq`: its error is `linearResidual`.
* `linearResidual_eq_iInf_integral`: `linearResidual` is the smallest mean squared error of a
  weighted sum of normal variables.
* `two_div_pi_mul_linearResidual_le`: the floor for one draw.
* `two_div_pi_mul_residual_le_integral`: the floor for the mean error over the random numbers.
* `weightingFloor`: some fixed numbers do as well as the random ones.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped MatrixOrder

universe u v

section Residual

variable {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {s : Finset ι} {b w : ι → ℝ}

/-- The sum that defines a matrix form only sees the weights in `s`. -/
theorem indicator_dotProduct (s : Finset ι) (w v : ι → ℝ) :
    (s : Set ι).indicator w ⬝ᵥ v = ∑ i ∈ s, w i * v i := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem, ite_mul]

/-- **A best linear prediction exists.** Some weights on `s` make the error of the prediction
uncorrelated with all numbers in `s`. -/
theorem exists_normal_equations (hM : M.PosSemidef) (s : Finset ι) (b : ι → ℝ) :
    ∃ w : ι → ℝ, ∀ j ∈ s, (M *ᵥ ((s : Set ι).indicator w - b)) j = 0 := by
  classical
  have RR : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have Rt : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa [IsHermitian] using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian
  generalize CFC.sqrt M = R at RR Rt
  let c : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 fun k => R k i
  obtain ⟨y, hy, z, hz, split⟩ :=
    (Submodule.span ℝ (c '' (s : Set ι))).exists_add_mem_mem_orthogonal (WithLp.toLp 2 (R *ᵥ b))
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hy
  refine ⟨w, fun j hj => ?_⟩
  have orth : inner ℝ (c j) z = 0 :=
    (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have image (k : ι) : (R *ᵥ ((s : Set ι).indicator w - b)) k = -z k := by
    have hk := congrArg (fun a : EuclideanSpace ℝ ι => a k) split
    have hw : (R *ᵥ (s : Set ι).indicator w) k = ∑ i ∈ s, w i * R k i := by
      rw [mulVec, dotProduct_comm, indicator_dotProduct]
    simp only [c, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hk
    rw [mulVec_sub, Pi.sub_apply, hw]
    linarith
  rw [← RR, ← mulVec_mulVec]
  have : ∑ k, R k j * z k = 0 := by
    rw [← orth, PiLp.inner_apply]
    simp [c, mul_comm]
  calc (R *ᵥ (R *ᵥ ((s : Set ι).indicator w - b))) j = ∑ k, R k j * -z k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        change R j k * (R *ᵥ ((s : Set ι).indicator w - b)) k = _
        rw [image k, ← congrFun (congrFun Rt j) k, transpose_apply]
    _ = 0 := by simp [this]

/-- The error of a best linear prediction is `linearResidual`. -/
theorem linearResidual_eq (hM : M.PosSemidef)
    (hw : ∀ j ∈ s, (M *ᵥ ((s : Set ι).indicator w - b)) j = 0) :
    linearResidual M s b = ((s : Set ι).indicator w - b) ⬝ᵥ M *ᵥ ((s : Set ι).indicator w - b) := by
  have nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by simpa using hM.dotProduct_mulVec_nonneg v
  refine le_antisymm (ciInf_le ⟨0, by rintro _ ⟨w', rfl⟩; exact nonneg _⟩ w) (le_ciInf fun w' => ?_)
  set v := (s : Set ι).indicator w - b
  have shift : (s : Set ι).indicator w' - b = v + (s : Set ι).indicator (w' - w) := by
    simp only [v, Set.indicator_sub']
    abel
  have cross : (s : Set ι).indicator (w' - w) ⬝ᵥ M *ᵥ v = 0 := by
    rw [indicator_dotProduct]
    exact Finset.sum_eq_zero fun j hj => by rw [hw j hj, mul_zero]
  have cross' : v ⬝ᵥ M *ᵥ (s : Set ι).indicator (w' - w) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have : Mᵀ = M := by simpa [IsHermitian] using hM.isHermitian
    rw [this, cross]
  rw [shift, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, cross, cross']
  linarith [nonneg ((s : Set ι).indicator (w' - w))]

/-- The error of a best linear prediction is minus its covariance with the wanted number. -/
theorem linearResidual_eq_neg (hM : M.PosSemidef)
    (hw : ∀ j ∈ s, (M *ᵥ ((s : Set ι).indicator w - b)) j = 0) :
    linearResidual M s b = -(b ⬝ᵥ M *ᵥ ((s : Set ι).indicator w - b)) := by
  rw [linearResidual_eq hM hw, sub_dotProduct, indicator_dotProduct,
    Finset.sum_eq_zero fun j hj => by rw [hw j hj, mul_zero], zero_sub]

end Residual

section Normal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : Type*} [Fintype κ]
  {G : κ → Ω → ℝ} {C : Matrix κ κ ℝ}

/-- The covariance of one normal variable with a weighted sum. -/
theorem covariance_sum_mul [IsFiniteMeasure P] (hG : ∀ k, MemLp (G k) 2 P)
    (hC : ∀ k l, cov[G k, G l; P] = C k l) (v : κ → ℝ) (k : κ) :
    cov[G k, fun ω => ∑ l, v l * G l ω; P] = (C *ᵥ v) k := by
  rw [covariance_fun_sum_right (fun l => (hG l).const_mul (v l)) (hG k)]
  simp only [covariance_const_mul_right, hC, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The mean square of a weighted sum of variables with mean zero. -/
theorem integral_sum_mul_sq [IsProbabilityMeasure P] (hG : ∀ k, MemLp (G k) 2 P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hC : ∀ k l, cov[G k, G l; P] = C k l) (v : κ → ℝ) :
    ∫ ω, (∑ k, v k * G k ω) ^ 2 ∂P = v ⬝ᵥ C *ᵥ v := by
  have mem : MemLp (fun ω => ∑ k, v k * G k ω) 2 P :=
    memLp_finsetSum _ fun k _ => (hG k).const_mul (v k)
  have mean : ∫ ω, ∑ k, v k * G k ω ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ => ((hG k).const_mul (v k)).integrable one_le_two]
    simp [integral_const_mul, h0]
  have := covariance_eq_sub mem mem
  rw [mean, mul_zero, sub_zero,
    covariance_fun_sum_left (fun k => (hG k).const_mul (v k)) mem] at this
  calc ∫ ω, (∑ k, v k * G k ω) ^ 2 ∂P
      = P[(fun ω => ∑ k, v k * G k ω) * fun ω => ∑ k, v k * G k ω] := by simp [sq]
    _ = v ⬝ᵥ C *ᵥ v := by
        rw [← this]
        simp [covariance_const_mul_left, covariance_sum_mul hG hC, dotProduct]

/-- A covariance matrix is positive semidefinite. -/
theorem posSemidef_of_covariance [IsProbabilityMeasure P] (hG : ∀ k, MemLp (G k) 2 P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hC : ∀ k l, cov[G k, G l; P] = C k l) : C.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext k l
    simp [← hC, covariance_comm]
  · rw [star_trivial, ← integral_sum_mul_sq hG h0 hC]
    exact integral_nonneg fun ω => sq_nonneg _

/-- If the mean of `D * h` is `c` times the mean of `h ^ 2`, then the mean of `D ^ 2` is at least
`c ^ 2` times the mean of `h ^ 2`. -/
theorem sq_mul_integral_sq_le {D h : Ω → ℝ} (hD : MemLp D 2 P) (hh : MemLp h 2 P) {c : ℝ}
    (hDh : ∫ ω, D ω * h ω ∂P = c * ∫ ω, h ω ^ 2 ∂P) :
    c ^ 2 * ∫ ω, h ω ^ 2 ∂P ≤ ∫ ω, D ω ^ 2 ∂P := by
  have key : 0 ≤ ∫ ω, (D ω - c * h ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have i₁ : Integrable (fun ω => D ω ^ 2) P := hD.integrable_sq
  have i₂ : Integrable (fun ω => 2 * c * (D ω * h ω)) P := (hD.integrable_mul hh).const_mul _
  have i₃ : Integrable (fun ω => c ^ 2 * h ω ^ 2) P := hh.integrable_sq.const_mul _
  have i₁₂ : Integrable (fun ω => D ω ^ 2 - 2 * c * (D ω * h ω)) P := i₁.sub i₂
  have expand : ∫ ω, (D ω - c * h ω) ^ 2 ∂P =
      ∫ ω, D ω ^ 2 ∂P - 2 * c * ∫ ω, D ω * h ω ∂P + c ^ 2 * ∫ ω, h ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub i₁ i₂, ← integral_add i₁₂ i₃]
    congr 1
    funext ω
    ring
  rw [hDh] at expand
  linarith

/-- A target whose covariances with all Gaussian coordinates are scaled by `c`
forces squared error at least `c ^ 2` times the best linear residual.
The covariances may be singular and the observed set may be empty. -/
theorem sq_mul_linearResidual_le {c : ℝ} (hG : HasGaussianLaw (fun ω k => G k ω) P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hC : ∀ k l, cov[G k, G l; P] = C k l) (s : Finset κ)
    (b : κ → ℝ) {q : (s → ℝ) → ℝ} (hq : Measurable q)
    (hq2 : MemLp (fun ω => q fun j => G j ω) 2 P) {T : Ω → ℝ} (hT : MemLp T 2 P)
    (hTG : ∀ k, ∫ ω, T ω * G k ω ∂P = c * (C *ᵥ b) k) :
    c ^ 2 * linearResidual C s b ≤ ∫ ω, (q (fun j => G j ω) - T ω) ^ 2 ∂P := by
  have := hG.isProbabilityMeasure
  have mem (k : κ) : MemLp (G k) 2 P := (hG.eval k).memLp_two
  have psd := posSemidef_of_covariance mem h0 hC
  have symm : Cᵀ = C := by simpa [IsHermitian] using psd.isHermitian
  obtain ⟨w, hw⟩ := exists_normal_equations psd s b
  set v := (s : Set κ).indicator w - b with hv
  let h : Ω → ℝ := fun ω => ∑ k, v k * G k ω
  have memh : MemLp h 2 P := memLp_finsetSum _ fun k _ => (mem k).const_mul (v k)
  have meanh : ∫ ω, h ω ∂P = 0 := by
    simp only [h]
    rw [integral_finsetSum _ fun k _ => ((mem k).const_mul (v k)).integrable one_le_two]
    simp [integral_const_mul, h0]
  have joint : HasGaussianLaw (fun ω => (fun j : s => G j ω, fun _ : Unit => h ω)) P := by
    have := hG.map_fun ((ContinuousLinearMap.pi fun j : s =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (j : κ)).prod
        (ContinuousLinearMap.pi fun _ : Unit =>
          ∑ k, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k))
    convert this using 2
    ext j
    · rfl
    · simp [h]
  have ind : IndepFun (fun ω (j : s) => G j ω) (fun ω (_ : Unit) => h ω) P := by
    refine joint.indepFun_of_covariance_eval fun j _ => ?_
    exact (covariance_sum_mul mem hC v j).trans (hw j j.2)
  have useless : ∫ ω, q (fun j => G j ω) * h ω ∂P = 0 := by
    have := IndepFun.integral_fun_mul_eq_mul_integral
      (ind.comp hq (measurable_pi_apply (X := fun _ : Unit => ℝ) ()))
      hq2.aestronglyMeasurable memh.aestronglyMeasurable
    simp only [Function.comp_def] at this
    rw [this, meanh, mul_zero]
  have residual := linearResidual_eq psd hw
  have size : ∫ ω, h ω ^ 2 ∂P = linearResidual C s b :=
    (integral_sum_mul_sq mem h0 hC v).trans residual.symm
  have wanted : ∫ ω, T ω * h ω ∂P = -(c * linearResidual C s b) := by
    calc ∫ ω, T ω * h ω ∂P = ∑ k, v k * ∫ ω, T ω * G k ω ∂P := by
          simp only [h, Finset.mul_sum]
          rw [integral_finsetSum]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [← integral_const_mul]
            congr 1
            funext ω
            ring
          · exact fun k _ => hT.integrable_mul ((mem k).const_mul (v k))
      _ = c * (v ⬝ᵥ C *ᵥ b) := by
          simp_rw [hTG, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = -(c * linearResidual C s b) := by
          rw [linearResidual_eq_neg psd hw, dotProduct_mulVec, ← mulVec_transpose, symm,
            dotProduct_comm]
          ring
  have product : ∫ ω, (q (fun j => G j ω) - T ω) * h ω ∂P = c * ∫ ω, h ω ^ 2 ∂P := by
    have i₁ : Integrable (fun ω => q (fun j => G j ω) * h ω) P := hq2.integrable_mul memh
    have i₂ : Integrable (fun ω => T ω * h ω) P := hT.integrable_mul memh
    simp_rw [sub_mul]
    rw [integral_sub i₁ i₂, useless, wanted, size]
    ring
  have := sq_mul_integral_sq_le (hq2.sub hT) memh product
  rwa [size] at this

/-- **The floor for one draw.** Let the variables `G k` be jointly normal with means zero and
covariance matrix `C`. Suppose the covariance of a wanted variable `T` with every `G k` is
`√(2 / π)` times the covariance of `∑ k, b k * G k` with `G k`. Take any guess of `T` that uses only
the `G j` with `j` in `s`. Its mean squared error is at least `2 / π` times the error of the best
linear prediction of `∑ k, b k * G k` from the same variables. -/
theorem two_div_pi_mul_linearResidual_le (hG : HasGaussianLaw (fun ω k => G k ω) P)
    (h0 : ∀ k, ∫ ω, G k ω ∂P = 0) (hC : ∀ k l, cov[G k, G l; P] = C k l) (s : Finset κ)
    (b : κ → ℝ) {q : (s → ℝ) → ℝ} (hq : Measurable q)
    (hq2 : MemLp (fun ω => q fun j => G j ω) 2 P) {T : Ω → ℝ} (hT : MemLp T 2 P)
    (hTG : ∀ k, ∫ ω, T ω * G k ω ∂P = √(2 / π) * (C *ᵥ b) k) :
    2 / π * linearResidual C s b ≤ ∫ ω, (q (fun j => G j ω) - T ω) ^ 2 ∂P := by
  simpa only [sq_sqrt (by positivity : 0 ≤ 2 / π)] using
    sq_mul_linearResidual_le hG h0 hC s b hq hq2 hT hTG

end Normal

section Signs

variable {ι : Type*}

/-- The numbers with squares `M i i` and with the signs of `g`. The sign of zero counts as `1`. -/
noncomputable def signedNumbers (M : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ :=
  fun i => √(M i i) * if 0 ≤ g i then 1 else -1

theorem signedNumbers_sq {M : Matrix ι ι ℝ} {i : ι} (hM : 0 ≤ M i i) (g : ι → ℝ) :
    signedNumbers M g i ^ 2 = M i i := by
  unfold signedNumbers
  split_ifs <;> simp [sq_sqrt hM]

variable [Fintype ι]

/-- Any function of finitely many signs is measurable and bounded. -/
theorem measurable_and_bounded_of_signs {κ : Type*} [Fintype κ] (a : κ → ℝ) (Q : (κ → ℝ) → ℝ) :
    Measurable (fun z : κ → ℝ => Q fun j => a j * if 0 ≤ z j then 1 else -1) ∧
      ∃ B, ∀ z : κ → ℝ, ‖Q fun j => a j * if 0 ≤ z j then 1 else -1‖ ≤ B := by
  classical
  let q : (κ → Bool) → ℝ := fun σ => Q fun j => a j * if σ j then 1 else -1
  have eq (z : κ → ℝ) : (Q fun j => a j * if 0 ≤ z j then 1 else -1)
      = q fun j => decide (0 ≤ z j) := by simp [q]
  constructor
  · simp_rw [eq]
    refine (measurable_of_finite q).comp (Measurable.of_eval fun j => ?_)
    refine measurable_to_bool ?_
    have : (fun z : κ → ℝ => decide (0 ≤ z j)) ⁻¹' {true} = {z | 0 ≤ z j} := by
      ext z
      simp
    rw [this]
    exact measurableSet_le measurable_const (measurable_pi_apply j)
  · obtain ⟨B, hB⟩ := (Set.finite_range fun σ => ‖q σ‖).bddAbove
    exact ⟨B, fun z => (eq z).symm ▸ hB ⟨_, rfl⟩⟩

/-- Every function of the signs of a random vector is square integrable. -/
theorem memLp_of_signs {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {κ : Type*} [Fintype κ] {Z : Ω → κ → ℝ} (hZ : Measurable Z) (a : κ → ℝ) (Q : (κ → ℝ) → ℝ) :
    MemLp (fun ω => Q fun j => a j * if 0 ≤ Z ω j then 1 else -1) 2 P := by
  obtain ⟨meas, B, hB⟩ := measurable_and_bounded_of_signs a Q
  exact .of_bound (meas.comp hZ).aestronglyMeasurable B (.of_forall fun ω => hB (Z ω))

end Signs

section Draws

variable {Ω : Type*} {ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] {p : Ω → ℝ}
  {A : Ω → Finset ι} {M : Matrix ι ι ℝ}

/-- The coordinates of a normal vector are jointly normal. -/
theorem hasGaussianLaw_coordinates (M : Matrix ι ι ℝ) :
    HasGaussianLaw (fun (g : EuclideanSpace ℝ ι) i => g i) (multivariateGaussian 0 M) :=
  IsGaussian.hasGaussianLaw_id.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℝ)

theorem integral_coordinate (M : Matrix ι ι ℝ) (i : ι) :
    ∫ g, g i ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) M = 0 := by
  have := ContinuousLinearMap.integral_comp_comm
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι))
    (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) M))
  simpa using this

/-- **What `linearResidual` means.** Let `g` be a normal vector with mean zero and covariance matrix
`M`. Then `linearResidual M s b` is the smallest mean squared error of a weighted sum of the `g i`
with `i` in `s` as a prediction of `∑ i, b i * g i`. -/
theorem linearResidual_eq_iInf_integral (hM : M.PosSemidef) (s : Finset ι) (b : ι → ℝ) :
    linearResidual M s b = ⨅ w : ι → ℝ,
      ∫ g, (∑ i ∈ s, w i * g i - ∑ i, b i * g i) ^ 2 ∂multivariateGaussian 0 M := by
  refine iInf_congr fun w => ?_
  rw [← integral_sum_mul_sq (P := multivariateGaussian 0 M) (G := fun i g => g i)
    (fun i => ((hasGaussianLaw_coordinates M).eval i).memLp_two) (integral_coordinate M)
    (covariance_eval_multivariateGaussian hM)]
  congr 1
  funext g
  have := indicator_dotProduct s w g
  rw [← this]
  simp [dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- The numbers with the signs of a normal vector have `√(2 / π)` times its covariances. -/
theorem integral_signedNumbers_mul (hM : M.PosSemidef) (b : ι → ℝ) (k : ι) :
    ∫ g, (∑ i, b i * signedNumbers M g i) * g k ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) M =
      √(2 / π) * (M *ᵥ b) k := by
  have law := hasGaussianLaw_coordinates M
  have single (i : ι) : ∫ g : EuclideanSpace ℝ ι, signedNumbers M g i * g k
      ∂multivariateGaussian 0 M = √(2 / π) * M k i := by
    have := sqrt_variance_mul_integral_sign_mul (law.prodMk i k) (integral_coordinate M i)
      (integral_coordinate M k)
    rw [variance_eval_multivariateGaussian hM, covariance_comm,
      covariance_eval_multivariateGaussian hM, ← integral_const_mul] at this
    rw [← this]
    congr 1
    funext g
    simp only [signedNumbers]
    ring
  have mem (i : ι) : MemLp (fun g : EuclideanSpace ℝ ι => signedNumbers M g i) 2
      (multivariateGaussian 0 M) :=
    memLp_of_signs (Z := fun g : EuclideanSpace ℝ ι => g.ofLp) (by fun_prop) (fun i => √(M i i))
      fun x => x i
  have int (i : ι) : Integrable (fun g : EuclideanSpace ℝ ι => b i * (signedNumbers M g i * g k))
      (multivariateGaussian 0 M) := ((mem i).integrable_mul (law.eval k).memLp_two).const_mul _
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => int i]
  simp_rw [integral_const_mul, single, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The squared error in one draw is integrable over the random numbers. -/
theorem integrable_sq_error (M : Matrix ι ι ℝ) (b : ι → ℝ) {s : Finset ι} (q : (s → ℝ) → ℝ) :
    Integrable (fun g : EuclideanSpace ℝ ι =>
      (q (fun j => signedNumbers M g j) - ∑ i, b i * signedNumbers M g i) ^ 2)
      (multivariateGaussian 0 M) :=
  (memLp_of_signs (Z := fun g : EuclideanSpace ℝ ι => g.ofLp) (by fun_prop) (fun i => √(M i i))
    fun x => q (fun j => x j) - ∑ i, b i * x i).integrable_sq

/-- **The floor for random numbers.** Let `g` be a normal vector with mean zero and covariance
matrix `M`. Give the numbers the signs of `g` and the squares `M i i`. Then the mean error of every
method is at least `2 / π` times the error of the best linear prediction under `M`. -/
theorem two_div_pi_mul_residual_le_integral (hp : ∀ ω, 0 ≤ p ω) (hM : M.PosSemidef)
    (b : Ω → ι → ℝ) (Q : Method fun ω => ↥(A ω)) :
    2 / π * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤
      ∫ g : EuclideanSpace ℝ ι, samplingError p A b Q (signedNumbers M g)
        ∂multivariateGaussian 0 M := by
  have ofLp : Measurable fun g : EuclideanSpace ℝ ι => g.ofLp := by fun_prop
  have one (ω : Ω) : 2 / π * linearResidual M (A ω) (b ω) ≤ ∫ g : EuclideanSpace ℝ ι,
      (Q ω (fun j => signedNumbers M g j) - ∑ i, b ω i * signedNumbers M g i) ^ 2
        ∂multivariateGaussian 0 M :=
    two_div_pi_mul_linearResidual_le (hasGaussianLaw_coordinates M) (integral_coordinate M)
      (covariance_eval_multivariateGaussian hM) (A ω) (b ω)
      (measurable_and_bounded_of_signs (fun j : A ω => √(M j j)) (Q ω)).1
      (memLp_of_signs (Z := fun (g : EuclideanSpace ℝ ι) (j : A ω) => g j) (by fun_prop)
        (fun j : A ω => √(M j j)) (Q ω))
      (memLp_of_signs ofLp (fun i => √(M i i)) fun x => ∑ i, b ω i * x i)
      (integral_signedNumbers_mul hM (b ω))
  have sum : ∫ g : EuclideanSpace ℝ ι, samplingError p A b Q (signedNumbers M g)
      ∂multivariateGaussian 0 M = ∑ ω, p ω * ∫ g : EuclideanSpace ℝ ι,
        (Q ω (fun j => signedNumbers M g j) - ∑ i, b ω i * signedNumbers M g i) ^ 2
          ∂multivariateGaussian 0 M := by
    simp only [samplingError, expectation]
    rw [integral_finsetSum _ fun ω _ => (integrable_sq_error M (b ω) (Q ω)).const_mul (p ω)]
    simp_rw [integral_const_mul]
  rw [sum, expectation, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  calc 2 / π * (p ω * linearResidual M (A ω) (b ω))
      = p ω * (2 / π * linearResidual M (A ω) (b ω)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (one ω) (hp ω)

end Draws

/-- **A floor for every method.** Some numbers `x` with `x i ^ 2 = M i i` give the method an error
of at least `2 / π` times the error of the best linear prediction under `M`. -/
theorem weightingFloor : WeightingFloor.{u, v} := by
  intro Ω ι _ _ p A b hp M hM Q
  classical
  have int : Integrable (fun g : EuclideanSpace ℝ ι => samplingError p A b Q (signedNumbers M g))
      (multivariateGaussian 0 M) :=
    integrable_finsetSum _ fun ω _ => (integrable_sq_error M (b ω) (Q ω)).const_mul (p ω)
  obtain ⟨g, hg⟩ := exists_integral_le int
  exact ⟨signedNumbers M g, fun i => signedNumbers_sq hM.diag_nonneg _,
    (two_div_pi_mul_residual_le_integral hp.nonneg hM b Q).trans hg⟩

end WeightedMeans.Statistics.Estimation
