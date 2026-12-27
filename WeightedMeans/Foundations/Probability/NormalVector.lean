module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

/-! # Covariance matrices and normal laws of real vectors

`HasCovarianceMatrix ν S` says that `S` is the covariance matrix of the law `ν` on `ι → ℝ`.
`normalVector m S` is the normal law on `ι → ℝ` with the mean `m` and the covariance matrix `S`. It
is Mathlib's `multivariateGaussian` without the Euclidean norm.

* `HasCovarianceMatrix.map_affine`: the image under `x ↦ c + A x` has the covariance matrix
  `A S Aᵀ`.
* `normalVector_map_affine`: the image of a normal law under `x ↦ c + A x` is normal, with the mean
  `c + A m` and the covariance matrix `A S Aᵀ`. The matrix `A` need not be square.
* `normalVector_map_dotProduct`: a linear combination of the coordinates is normal.
* `normalVector_diagonal`: if the covariance matrix is diagonal, the coordinates are independent.
* `normalVector_inj`: two normal laws are equal only if their means and covariance matrices are.
-/

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped NNReal RealInnerProductSpace

variable {ι κ : Type*}

/-- The law `ν` of a real vector has finite variances, and `S` is its covariance matrix. -/
structure HasCovarianceMatrix (ν : Measure (ι → ℝ)) (S : Matrix ι ι ℝ) : Prop where
  memLp : ∀ i, MemLp (fun x => x i) 2 ν
  covariance_eq : ∀ i j, cov[fun x => x i, fun x => x j; ν] = S i j

/-- A law has only one covariance matrix. -/
theorem HasCovarianceMatrix.unique {ν : Measure (ι → ℝ)} {S S' : Matrix ι ι ℝ}
    (h : HasCovarianceMatrix ν S) (h' : HasCovarianceMatrix ν S') : S = S' := by
  ext i j
  rw [← h.covariance_eq, h'.covariance_eq]

/-- The covariance matrix of an image under an affine map. -/
theorem HasCovarianceMatrix.map_affine [Fintype ι] [Fintype κ] {ν : Measure (ι → ℝ)}
    [IsProbabilityMeasure ν] {S : Matrix ι ι ℝ} (h : HasCovarianceMatrix ν S) (c : κ → ℝ)
    (A : Matrix κ ι ℝ) :
    HasCovarianceMatrix (ν.map fun x => c + A *ᵥ x) (A * S * Aᵀ) := by
  have measurable : Measurable fun x : ι → ℝ => c + A *ᵥ x := by fun_prop
  have part (i : κ) : MemLp (fun x : ι → ℝ => ∑ k, A i k * x k) 2 ν :=
    memLp_finsetSum _ fun k _ => (h.memLp k).const_mul (A i k)
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      measurable.aemeasurable).2 ?_
    exact (memLp_const (c i)).add (part i)
  · rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable.aemeasurable]
    change cov[fun x => c i + ∑ k, A i k * x k, fun x => c j + ∑ k, A j k * x k; ν] = _
    rw [covariance_const_add_left ((part i).integrable one_le_two),
      covariance_const_add_right ((part j).integrable one_le_two),
      covariance_fun_sum_fun_sum (fun k => (h.memLp k).const_mul _)
        fun k => (h.memLp k).const_mul _]
    simp only [covariance_const_mul_left, covariance_const_mul_right, h.covariance_eq,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The normal law on `ι → ℝ` with the mean `m` and the covariance matrix `S`. -/
noncomputable def normalVector (m : ι → ℝ) (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (multivariateGaussian (toLp 2 m) S).map ofLp

instance (m : ι → ℝ) (S : Matrix ι ι ℝ) : IsProbabilityMeasure (normalVector m S) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem hasCovarianceMatrix_normalVector (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasCovarianceMatrix (normalVector m S) S := by
  have measurable : Measurable (ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      measurable.aemeasurable).2 ?_
    exact IsGaussian.memLp_two_id.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  · rw [normalVector, covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable.aemeasurable]
    exact covariance_eval_multivariateGaussian hS i j

/-- The mean of a normal law. -/
theorem integral_eval_normalVector (m : ι → ℝ) (S : Matrix ι ι ℝ) (i : ι) :
    ∫ x, x i ∂(normalVector m S) = m i := by
  have measurable : Measurable fun x : ι → ℝ => x i := measurable_pi_apply i
  rw [normalVector, integral_map (by fun_prop) measurable.aestronglyMeasurable]
  have := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm
    (μ := multivariateGaussian (toLp 2 m) S) IsGaussian.integrable_id
  rwa [integral_id_multivariateGaussian] at this

/-- Two normal laws are equal exactly if they have the same mean and the same covariance matrix. -/
theorem normalVector_inj {m m' : ι → ℝ} {S S' : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hS' : S'.PosSemidef) : normalVector m S = normalVector m' S' ↔ m = m' ∧ S = S' := by
  refine ⟨fun h => ⟨funext fun i => ?_, ?_⟩, fun ⟨hm, hS⟩ => by rw [hm, hS]⟩
  · rw [← integral_eval_normalVector m S i, h, integral_eval_normalVector]
  · exact (hasCovarianceMatrix_normalVector m hS).unique
      (h ▸ hasCovarianceMatrix_normalVector m' hS')

/-- The characteristic function of a normal law. -/
theorem charFun_map_toLp_normalVector (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (t : ι → ℝ) :
    charFun ((normalVector m S).map (toLp 2)) (toLp 2 t) =
      Complex.exp ((t ⬝ᵥ m : ℝ) * Complex.I - (t ⬝ᵥ S *ᵥ t : ℝ) / 2) := by
  have : (normalVector m S).map (toLp 2) = multivariateGaussian (toLp 2 m) S := by
    rw [normalVector, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  rw [this, charFun_multivariateGaussian hS]
  congr 3
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **An affine image of a normal law is normal.** -/
theorem normalVector_map_affine (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : κ → ℝ)
    (A : Matrix κ ι ℝ) :
    (normalVector m S).map (fun x => c + A *ᵥ x) = normalVector (c + A *ᵥ m) (A * S * Aᵀ) := by
  have hT : (A * S * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  have measurable : Measurable fun x : ι → ℝ => c + A *ᵥ x := by fun_prop
  have back (ν : Measure (κ → ℝ)) : (ν.map (toLp 2)).map ofLp = ν := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  rw [← back (Measure.map _ _), ← back (normalVector _ _)]
  congr 1
  have : IsProbabilityMeasure (((normalVector m S).map fun x => c + A *ᵥ x).map (toLp 2)) := by
    rw [Measure.map_map (by fun_prop) measurable]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure ((normalVector (c + A *ᵥ m) (A * S * Aᵀ)).map (toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  obtain ⟨t, rfl⟩ : ∃ u, toLp 2 u = t := ⟨ofLp t, rfl⟩
  have turn (x : ι → ℝ) : t ⬝ᵥ (c + A *ᵥ x) = t ⬝ᵥ c + (Aᵀ *ᵥ t) ⬝ᵥ x := by
    rw [dotProduct_add, dotProduct_mulVec, mulVec_transpose]
  have lhs : charFun (((normalVector m S).map fun x => c + A *ᵥ x).map (toLp 2)) (toLp 2 t) =
      Complex.exp ((t ⬝ᵥ c : ℝ) * Complex.I) *
        charFun ((normalVector m S).map (toLp 2)) (toLp 2 (Aᵀ *ᵥ t)) := by
    rw [Measure.map_map (by fun_prop) measurable, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, turn]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  rw [lhs, charFun_map_toLp_normalVector m hS, charFun_map_toLp_normalVector _ hT,
    ← Complex.exp_add, turn]
  have quadratic : (Aᵀ *ᵥ t) ⬝ᵥ S *ᵥ Aᵀ *ᵥ t = t ⬝ᵥ (A * S * Aᵀ) *ᵥ t := by
    have move (w : ι → ℝ) : (Aᵀ *ᵥ t) ⬝ᵥ w = t ⬝ᵥ A *ᵥ w := by
      rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [move, mulVec_mulVec, mulVec_mulVec]
  rw [quadratic]
  congr 1
  push_cast
  ring

/-- **A linear combination of the coordinates of a normal vector is normal.** -/
theorem normalVector_map_dotProduct (m : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u : ι → ℝ) : (normalVector m S).map (fun x => u ⬝ᵥ x) =
      gaussianReal (u ⬝ᵥ m) (.mk (u ⬝ᵥ S *ᵥ u) (hS.dotProduct_mulVec_nonneg u)) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have turn : charFun ((normalVector m S).map fun x => u ⬝ᵥ x) t =
      charFun ((normalVector m S).map (toLp 2)) (toLp 2 (t • u)) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, smul_dotProduct,
      RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [turn, charFun_map_toLp_normalVector m hS, charFun_gaussianReal]
  congr 1
  change ((t • u ⬝ᵥ m : ℝ) : ℂ) * Complex.I - ((t • u ⬝ᵥ S *ᵥ (t • u) : ℝ) : ℂ) / 2 =
    t * ((u ⬝ᵥ m : ℝ) : ℂ) * Complex.I - ((u ⬝ᵥ S *ᵥ u : ℝ) : ℂ) * t ^ 2 / 2
  rw [mulVec_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
  push_cast [smul_eq_mul]
  ring

/-- If the covariance matrix is diagonal, the coordinates of a normal vector are independent. -/
theorem normalVector_diagonal (m : ι → ℝ) (v : ι → ℝ≥0) :
    normalVector m (diagonal fun i => (v i : ℝ)) =
      Measure.pi fun i => gaussianReal (m i) (v i) := by
  have back (ν : Measure (ι → ℝ)) : (ν.map (toLp 2)).map ofLp = ν := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have hS : (diagonal fun i => (v i : ℝ)).PosSemidef := PosSemidef.diagonal fun i => (v i).2
  rw [← back (normalVector _ _), ← back (Measure.pi _)]
  congr 1
  have : IsProbabilityMeasure ((normalVector m (diagonal fun i => (v i : ℝ))).map (toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have : IsProbabilityMeasure
      ((Measure.pi fun i => gaussianReal (m i) (v i)).map (toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  obtain ⟨t, rfl⟩ : ∃ u, toLp 2 u = t := ⟨ofLp t, rfl⟩
  rw [charFun_map_toLp_normalVector m hS, charFun_pi]
  simp only [charFun_gaussianReal, ← Complex.exp_sum, dotProduct, mulVec_diagonal]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end WeightedMeans.Foundations.Probability
