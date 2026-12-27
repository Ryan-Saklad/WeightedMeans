module

public import WeightedMeans.Foundations.Decision.Minimax
public import WeightedMeans.Foundations.Decision.SaddlePointOneCompactSide
public import WeightedMeans.Statistics.Estimation.WeightingFloor
import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

/-! # The best weighted sum is within a factor `π / 2` of every method

A random draw shows a part of the unknown numbers `x i`, and a linear function of all of them is
wanted. The squared error of a weighting at `x` is a matrix form in its weights, with the matrix
`x xᵀ`. So its worst error is at most its largest mean squared error when `x` is random with a
covariance matrix `M` from a convex and compact set. The minimax theorem gives a least favourable
`M`: some weights do as well for all these matrices as the best linear prediction does under this
one. By the floor in `WeightingFloor.lean` no method can do better by more than the factor `π / 2`.

* `exists_smallest_kernel`: a convex set of covariance matrices has a member with the smallest
  kernel.
* `exists_weights_le_linearResidual`: a least favourable covariance matrix exists, for every convex
  and compact set of covariance matrices.
* `weightingReachesResidual` and `weightingWithinHalfPi`: the theorems for numbers whose squares lie
  in a convex and compact set.
* `exists_weights_worstRisk_le` and `exists_weights_of_abs_le`: the same with worst cases, and for
  numbers with known bounds.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped MatrixOrder

universe u v

section Forms

variable {κ : Type*} [Fintype κ] {M : Matrix κ κ ℝ}

/-- The form of a positive semidefinite matrix is convex. -/
theorem form_combination_le (hM : M.PosSemidef) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a + c = 1)
    (u v : κ → ℝ) : (a • u + c • v) ⬝ᵥ M *ᵥ (a • u + c • v) ≤
      a * (u ⬝ᵥ M *ᵥ u) + c * (v ⬝ᵥ M *ᵥ v) := by
  have nonneg := hM.dotProduct_mulVec_nonneg (u - v)
  rw [star_trivial] at nonneg
  have gap : a * (u ⬝ᵥ M *ᵥ u) + c * (v ⬝ᵥ M *ᵥ v) - (a • u + c • v) ⬝ᵥ M *ᵥ (a • u + c • v) =
      a * c * ((u - v) ⬝ᵥ M *ᵥ (u - v)) := by
    obtain rfl : c = 1 - a := by linarith
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_sub,
      sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  linarith [mul_nonneg (mul_nonneg ha hc) nonneg]

/-- **The smallest kernel.** A convex set of positive semidefinite matrices has a member `M₀` such
that every vector with `M₀ *ᵥ v = 0` also has `M *ᵥ v = 0` for all other members `M`. -/
theorem exists_smallest_kernel {S : Set (Matrix κ κ ℝ)} (ne : S.Nonempty) (cS : Convex ℝ S)
    (psd : ∀ M ∈ S, M.PosSemidef) : ∃ M₀ ∈ S, ∀ M ∈ S, ∀ v, M₀ *ᵥ v = 0 → M *ᵥ v = 0 := by
  obtain ⟨M₀, hM₀, least⟩ := (measure fun M : Matrix κ κ ℝ =>
    Module.finrank ℝ (LinearMap.ker M.mulVecLin)).wf.has_min S ne
  refine ⟨M₀, hM₀, fun M hM v hv => ?_⟩
  have half : (1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M ∈ S :=
    cS hM₀ hM (by norm_num) (by norm_num) (by norm_num)
  have split {u : κ → ℝ} (hu : ((1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M) *ᵥ u = 0) :
      M₀ *ᵥ u = 0 ∧ M *ᵥ u = 0 := by
    have h₀ := (psd M₀ hM₀).dotProduct_mulVec_nonneg u
    have h₁ := (psd M hM).dotProduct_mulVec_nonneg u
    have sum : (1 / 2 : ℝ) * (star u ⬝ᵥ M₀ *ᵥ u) + 1 / 2 * (star u ⬝ᵥ M *ᵥ u) = 0 := by
      have := congrArg (star u ⬝ᵥ ·) hu
      simpa only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        dotProduct_zero] using this
    exact ⟨(psd M₀ hM₀).dotProduct_mulVec_zero_iff.1 (by linarith),
      (psd M hM).dotProduct_mulVec_zero_iff.1 (by linarith)⟩
  have same : LinearMap.ker ((1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M).mulVecLin =
      LinearMap.ker M₀.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le (fun u hu => (split hu).1) (not_lt.1 (least _ half))
  exact (split (same.symm ▸ hv : v ∈ LinearMap.ker
    ((1 / 2 : ℝ) • M₀ + (1 / 2 : ℝ) • M).mulVecLin)).2

end Forms

section Weights

variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] {p : Ω → ℝ} {A : Ω → Finset κ} {b : Ω → κ → ℝ}

/-- The mean squared error of weighted sums of random numbers with mean zero and covariance matrix
`M`. In draw `ω` the sum has the weights `W ω i` for `i` in `A ω`. -/
noncomputable def weightingForm (p : Ω → ℝ) (A : Ω → Finset κ) (b W : Ω → κ → ℝ)
    (M : Matrix κ κ ℝ) : ℝ :=
  expectation p fun ω =>
    ((A ω : Set κ).indicator (W ω) - b ω) ⬝ᵥ M *ᵥ ((A ω : Set κ).indicator (W ω) - b ω)

theorem continuous_weightingForm_left (M : Matrix κ κ ℝ) :
    Continuous fun W => weightingForm p A b W M := by
  have error (ω : Ω) : Continuous fun W : Ω → κ → ℝ => (A ω : Set κ).indicator (W ω) - b ω := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ A ω
    · simpa [hi] using by fun_prop
    · simpa [hi] using by fun_prop
  unfold weightingForm expectation
  exact continuous_finsetSum _ fun ω _ => continuous_const.mul
    ((error ω).dotProduct (continuous_const.matrix_mulVec (error ω)))

theorem continuous_weightingForm_right (W : Ω → κ → ℝ) : Continuous (weightingForm p A b W) := by
  unfold weightingForm expectation
  exact continuous_finsetSum _ fun ω _ => continuous_const.mul
    (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))

theorem convexOn_weightingForm (hp : ∀ ω, 0 ≤ p ω) {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ fun W => weightingForm p A b W M := by
  refine ⟨convex_univ, fun W _ W' _ a c ha hc h => ?_⟩
  simp only [weightingForm, expectation, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have error : (A ω : Set κ).indicator ((a • W + c • W') ω) - b ω =
      a • ((A ω : Set κ).indicator (W ω) - b ω) + c • ((A ω : Set κ).indicator (W' ω) - b ω) := by
    obtain rfl : c = 1 - a := by linarith
    ext i
    by_cases hi : i ∈ A ω <;> simp [hi] <;> ring
  rw [error]
  calc _ ≤ p ω * _ := mul_le_mul_of_nonneg_left (form_combination_le hM ha hc h _ _) (hp ω)
    _ = _ := by ring

theorem concaveOn_weightingForm {S : Set (Matrix κ κ ℝ)} (cS : Convex ℝ S) (W : Ω → κ → ℝ) :
    ConcaveOn ℝ S (weightingForm p A b W) := by
  refine ⟨cS, fun M _ N _ a c _ _ _ => le_of_eq ?_⟩
  simp only [weightingForm, expectation, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Large weights are of no use.** Take a convex set of covariance matrices and a bound `c`. There
is a radius `R` such that weights with errors at most `c` for all these matrices can be replaced by
weights of size at most `R` with the same errors. -/
theorem exists_bounded_weights (hp : ∀ ω, 0 ≤ p ω) {S : Set (Matrix κ κ ℝ)} (ne : S.Nonempty)
    (cS : Convex ℝ S) (psd : ∀ M ∈ S, M.PosSemidef) (A : Ω → Finset κ) (b : Ω → κ → ℝ) (c : ℝ) :
    ∃ R, ∀ W, (∀ M ∈ S, weightingForm p A b W M ≤ c) →
      ∃ W', ‖W'‖ ≤ R ∧ ∀ M ∈ S, weightingForm p A b W' M = weightingForm p A b W M := by
  classical
  obtain ⟨M₀, hM₀, small⟩ := exists_smallest_kernel ne cS psd
  obtain ⟨B, hB⟩ : ∃ B : Matrix κ κ ℝ, M₀ = Bᵀ * B := by
    refine ⟨CFC.sqrt M₀, ?_⟩
    have symm : (CFC.sqrt M₀)ᵀ = CFC.sqrt M₀ := by
      simpa [IsHermitian] using (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M₀)).isHermitian
    rw [symm, CFC.sqrt_mul_sqrt_self M₀ (psd M₀ hM₀).nonneg]
  let T : (Ω → κ → ℝ) →ₗ[ℝ] (Ω → κ → ℝ) :=
    { toFun := fun W ω => √(p ω) • B *ᵥ (A ω : Set κ).indicator (W ω)
      map_add' := fun W W' => by
        ext ω k
        simp [Set.indicator_add', mulVec_add, mul_add]
      map_smul' := fun a W => by
        ext ω k
        have : (A ω : Set κ).indicator (a • W ω) = a • (A ω : Set κ).indicator (W ω) := by
          ext i
          by_cases hi : i ∈ A ω <;> simp [hi]
        simp [this, mulVec_smul, mul_left_comm] }
  let t : Ω → κ → ℝ := fun ω => √(p ω) • B *ᵥ b ω
  have form (W : Ω → κ → ℝ) :
      weightingForm p A b W M₀ = ∑ ω, ∑ k, (T W ω k - t ω k) ^ 2 := by
    refine Finset.sum_congr rfl fun ω _ => ?_
    have gram (v : κ → ℝ) : v ⬝ᵥ M₀ *ᵥ v = ∑ k, (B *ᵥ v) k ^ 2 := by
      rw [hB, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      simp [dotProduct, sq]
    beta_reduce
    rw [gram, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T, t, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, mulVec_sub,
      Pi.sub_apply]
    rw [← mul_sub, mul_pow, sq_sqrt (hp ω)]
  have : CompleteSpace (LinearMap.range T) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨K, Kpos, hK⟩ := (LinearMap.toContinuousLinearMap T.rangeRestrict).exists_preimage_norm_le
    T.surjective_rangeRestrict
  refine ⟨K * (‖t‖ + √c), fun W hW => ?_⟩
  obtain ⟨W', same, bound⟩ := hK (T.rangeRestrict W)
  have same : T W' = T W := congrArg Subtype.val same
  refine ⟨W', bound.trans (mul_le_mul_of_nonneg_left ?_ Kpos.le), fun M hM => ?_⟩
  · have close : ‖T W - t‖ ≤ √c := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg c)).2 fun ω =>
        (pi_norm_le_iff_of_nonneg (sqrt_nonneg c)).2 fun k => abs_le_sqrt ?_
      calc (T W ω k - t ω k) ^ 2 ≤ ∑ k, (T W ω k - t ω k) ^ 2 :=
            Finset.single_le_sum (f := fun k => (T W ω k - t ω k) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
        _ ≤ ∑ ω, ∑ k, (T W ω k - t ω k) ^ 2 :=
            Finset.single_le_sum (f := fun ω => ∑ k, (T W ω k - t ω k) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ ω)
        _ ≤ c := (form W).symm.trans_le (hW M₀ hM₀)
    calc ‖T.rangeRestrict W‖ = ‖T W‖ := rfl
      _ ≤ ‖t‖ + ‖T W - t‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ ‖t‖ + √c := by gcongr
  · refine Finset.sum_congr rfl fun ω _ => ?_
    beta_reduce
    by_cases zero : p ω = 0
    · simp [zero]
    have root : √(p ω) ≠ 0 := (sqrt_pos.2 ((hp ω).lt_of_ne' zero)).ne'
    set v := (A ω : Set κ).indicator (W ω)
    set v' := (A ω : Set κ).indicator (W' ω)
    have kernel : M *ᵥ (v' - v) = 0 := by
      refine small M hM _ ?_
      have : B *ᵥ v' = B *ᵥ v := by
        have := congrFun same ω
        exact smul_right_injective _ root this
      rw [hB, ← mulVec_mulVec, mulVec_sub, this, sub_self, mulVec_zero]
    have symm : Mᵀ = M := by simpa [IsHermitian] using (psd M hM).isHermitian
    have split : v' - b ω = (v - b ω) + (v' - v) := by abel
    have cross : (v' - v) ⬝ᵥ M *ᵥ (v - b ω) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, symm, kernel, zero_dotProduct]
    rw [split, mulVec_add, kernel, add_zero, add_dotProduct, cross, add_zero]

/-- **A least favourable covariance matrix.** Take a convex and compact set `S` of covariance
matrices. Some weights and some `M₀` in `S` have this property: for every matrix in `S` the error
of the weights is at most the error of the best linear prediction under `M₀`. -/
theorem exists_weights_le_linearResidual (hp : ∀ ω, 0 ≤ p ω) {S : Set (Matrix κ κ ℝ)}
    (ne : S.Nonempty) (cS : Convex ℝ S) (kS : IsCompact S) (psd : ∀ M ∈ S, M.PosSemidef)
    (A : Ω → Finset κ) (b : Ω → κ → ℝ) :
    ∃ W, ∃ M₀ ∈ S, ∀ M ∈ S, weightingForm p A b W M ≤
      expectation p fun ω => linearResidual M₀ (A ω) (b ω) := by
  obtain ⟨W, -, M₀, hM₀, saddle⟩ := exists_isSaddlePointOn_of_replace
    (X := (Set.univ : Set (Ω → κ → ℝ))) (f := weightingForm p A b) Set.univ_nonempty convex_univ
    isClosed_univ ne cS kS
    (fun M _ => (continuous_weightingForm_left M).continuousOn.lowerSemicontinuousOn)
    (fun M hM => convexOn_weightingForm hp (psd M hM))
    (fun W _ => (continuous_weightingForm_right W).continuousOn.upperSemicontinuousOn)
    (fun W _ => (concaveOn_weightingForm cS W).quasiconcaveOn) fun c => by
      obtain ⟨R, hR⟩ := exists_bounded_weights hp ne cS psd A b c
      refine ⟨R, fun W _ hW => ?_⟩
      obtain ⟨W', small, same⟩ := hR W hW
      exact ⟨W', trivial, small, fun M hM => (same M hM).le⟩
  choose w hw using fun ω => exists_normal_equations (psd M₀ hM₀) (A ω) (b ω)
  refine ⟨W, M₀, hM₀, fun M hM => (saddle w trivial M hM).trans_eq ?_⟩
  exact Finset.sum_congr rfl fun ω _ =>
    congrArg (p ω * ·) (linearResidual_eq (psd M₀ hM₀) (hw ω)).symm

end Weights

section Squares

variable {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)}

/-- All covariance matrices whose diagonal lies in `D`. -/
def covariancesIn (D : Set (ι → ℝ)) : Set (Matrix ι ι ℝ) := {M | M.PosSemidef ∧ M.diag ∈ D}

omit [Fintype ι] in
theorem convex_covariancesIn (hD : Convex ℝ D) : Convex ℝ (covariancesIn D) := by
  rintro M ⟨hM, dM⟩ N ⟨hN, dN⟩ a c ha hc h
  exact ⟨(hM.smul ha).add (hN.smul hc), by simpa using hD dM dN ha hc h⟩

/-- An entry of a positive semidefinite matrix is at most the mean of two diagonal entries. -/
theorem abs_entry_le {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i j : ι) :
    |M i j| ≤ (M i i + M j j) / 2 := by
  classical
  have symm : M j i = M i j := by simpa using hM.isHermitian.apply i j
  have plus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have minus := hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct, mulVec_single_one, single_one_dotProduct, col_apply, symm] at plus minus
  rw [abs_le]
  constructor <;> linarith

theorem isCompact_covariancesIn (hD : IsCompact D) : IsCompact (covariancesIn D) := by
  obtain ⟨B, hB⟩ := hD.isBounded.exists_norm_le
  have box : IsCompact {M : Matrix ι ι ℝ | ∀ i, i ∈ Set.univ → ∀ j, j ∈ Set.univ →
      M i j ∈ Set.Icc (-B) B} :=
    isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => isCompact_Icc
  refine box.of_isClosed_subset
    (isClosed_setOfPred_posSemidef.inter (hD.isClosed.preimage continuous_id.matrix_diag)) ?_
  rintro M ⟨hM, dM⟩ i - j -
  have diag (k : ι) : M k k ≤ B :=
    (le_abs_self _).trans ((norm_le_pi_norm M.diag k).trans (hB _ dM))
  have := abs_le.1 ((abs_entry_le hM i j).trans (by linarith [diag i, diag j] : _ ≤ B))
  exact ⟨this.1, this.2⟩

omit [Fintype ι] in
/-- Fixed numbers `x` count as the covariance matrix `x xᵀ`. -/
theorem vecMulVec_mem_covariancesIn {x : ι → ℝ} (hx : x ∈ squaresIn D) :
    vecMulVec x x ∈ covariancesIn D := by
  refine ⟨by simpa using posSemidef_vecMulVec_self_star x, ?_⟩
  have : (vecMulVec x x).diag = fun i => x i ^ 2 := by
    ext i
    simp [vecMulVec_apply, sq]
  rw [this]
  exact hx

variable {Ω : Type*} [Fintype Ω]

/-- The error of a weighting at fixed numbers `x` is its form at the matrix `x xᵀ`. -/
theorem samplingError_weighting (p : Ω → ℝ) (A : Ω → Finset ι) (b W : Ω → ι → ℝ) (x : ι → ℝ) :
    samplingError p A b (weighting fun ω (j : A ω) => W ω j) x =
      weightingForm p A b W (vecMulVec x x) := by
  refine Finset.sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  have error : ((A ω : Set ι).indicator (W ω) - b ω) ⬝ᵥ x =
      ∑ j : A ω, W ω j * x j - ∑ i, b ω i * x i := by
    rw [sub_dotProduct, indicator_dotProduct, Finset.sum_coe_sort (A ω) fun j => W ω j * x j]
    rfl
  simp only [weighting]
  rw [← error, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp [sq]

end Squares

/-- **A weighting that is as good as linear prediction.** Some covariance matrix `M` with diagonal
in `D` and some weights have this property: the error of the weighting is never larger than the
error of the best linear prediction under `M`. -/
theorem weightingReachesResidual : WeightingReachesResidual.{u, v} := by
  intro Ω ι _ _ p A b D hp cD kD ⟨x₀, hx₀⟩
  obtain ⟨W, M, hM, bound⟩ := exists_weights_le_linearResidual hp.nonneg
    ⟨_, vecMulVec_mem_covariancesIn hx₀⟩ (convex_covariancesIn cD) (isCompact_covariancesIn kD)
    (fun M hM => hM.1) A b
  exact ⟨fun ω j => W ω j, M, hM.1, hM.2, fun y hy =>
    (samplingError_weighting p A b W y).trans_le (bound _ (vecMulVec_mem_covariancesIn hy))⟩

/-- **The best weighting is within a factor `π / 2` of every method.** -/
theorem weightingWithinHalfPi : WeightingWithinHalfPi.{u, v} := by
  intro Ω ι _ _ p A b D hp cD kD ne
  obtain ⟨w, M, hM, dM, bound⟩ := weightingReachesResidual p A b D hp cD kD ne
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨x, hx, floor⟩ := weightingFloor p A b hp M hM Q
  have mem : x ∈ squaresIn D := by
    have : (fun i => x i ^ 2) = M.diag := funext hx
    simpa only [squaresIn, Set.mem_ofPred_eq, this] using dM
  refine ⟨x, mem, fun y hy => (bound y hy).trans ?_⟩
  calc expectation p (fun ω => linearResidual M (A ω) (b ω))
      = π / 2 * (2 / π * expectation p fun ω => linearResidual M (A ω) (b ω)) := by
        field_simp
    _ ≤ π / 2 * samplingError p A b Q x := by gcongr

section Consequences

variable {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] {p : Ω → ℝ}

/-- **The same with worst cases.** Some weights have a worst error of at most `π / 2` times the
worst error of every method whose error is bounded. -/
theorem exists_weights_worstRisk_le (hp : IsProbVec p) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    {D : Set (ι → ℝ)} (cD : Convex ℝ D) (kD : IsCompact D) (ne : (squaresIn D).Nonempty) :
    ∃ w : (ω : Ω) → A ω → ℝ, ∀ Q : Method fun ω => ↥(A ω),
      BddAbove (samplingError p A b Q '' squaresIn D) →
        worstRisk (samplingError p A b (weighting w)) (squaresIn D) ≤
          π / 2 * worstRisk (samplingError p A b Q) (squaresIn D) := by
  obtain ⟨w, hw⟩ := weightingWithinHalfPi p A b D hp cD kD ne
  refine ⟨w, fun Q bdd => ?_⟩
  obtain ⟨x, hx, bound⟩ := hw Q
  exact worstRisk_le ne fun y hy =>
    (bound y hy).trans (mul_le_mul_of_nonneg_left (le_worstRisk bdd hx) (by positivity))

/-- **Numbers with known bounds.** Suppose `|x i| ≤ B i` for all `i`. Then some weights are within a
factor `π / 2` of every method. -/
theorem exists_weights_of_abs_le (hp : IsProbVec p) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    {B : ι → ℝ} (hB : ∀ i, 0 ≤ B i) :
    ∃ w : (ω : Ω) → A ω → ℝ, ∀ Q : Method fun ω => ↥(A ω), ∃ x : ι → ℝ, (∀ i, |x i| ≤ B i) ∧
      ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) →
        samplingError p A b (weighting w) y ≤ π / 2 * samplingError p A b Q x := by
  let D : Set (ι → ℝ) := Set.univ.pi fun i => Set.Icc 0 (B i ^ 2)
  have mem (x : ι → ℝ) : x ∈ squaresIn D ↔ ∀ i, |x i| ≤ B i := by
    simp only [D, squaresIn, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, sq_nonneg, true_and]
    exact forall_congr' fun i => by rw [← abs_of_nonneg (hB i), ← sq_le_sq, abs_of_nonneg (hB i)]
  obtain ⟨w, hw⟩ := weightingWithinHalfPi p A b D hp
    (convex_pi fun i _ => convex_Icc 0 (B i ^ 2)) (isCompact_univ_pi fun i => isCompact_Icc)
    ⟨0, (mem 0).2 fun i => by simpa using hB i⟩
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨x, hx, bound⟩ := hw Q
  exact ⟨x, (mem x).1 hx, fun y hy => bound y ((mem y).2 hy)⟩

end Consequences

end WeightedMeans.Statistics.Estimation
