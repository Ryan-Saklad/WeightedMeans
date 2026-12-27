module

public import WeightedMeans.Statistics.Estimation.WeightingCertificateDual
public import WeightedMeans.Statistics.Estimation.WeightingCertificateStatement
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

@[expose] public section

/-! # Certifying the worst covariance error of given real weights

Chen, Valiant and Valiant, *Worst-case analysis for randomly collected
data* (2020), §2.1, equation (2), give the covariance relaxation for a
fixed rule under unit bounds, and §2.2 addresses optimization over rules.
Here the diagonal budget varies over a compact convex set. Independent
observation errors have their own coordinatewise contribution.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

variable {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
  {p : Ω → ℝ} {r : Ω → ι → ℝ} {n l : ι → ℝ}

private def residualForm (p : Ω → ℝ) (r : Ω → ι → ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun M := expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω
  map_add' M N := by simp only [add_mulVec, dotProduct_add, expectation_add]
  map_smul' c M := by
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
      expectation_const_mul]

private theorem residualForm_rank_one (p : Ω → ℝ) (r : Ω → ι → ℝ) (x : ι → ℝ) :
    residualForm p r (vecMulVec x x) = expectation p fun ω => (r ω ⬝ᵥ x)^2 := by
  refine Finset.sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  change r ω ⬝ᵥ vecMulVec x x *ᵥ r ω = (r ω ⬝ᵥ x)^2
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp [sq]

/-- The expected squared residual is the quadratic form of its Gram matrix. -/
theorem residualGram_form (p : Ω → ℝ) (r : Ω → ι → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ residualGram p r *ᵥ x = expectation p fun ω => (r ω ⬝ᵥ x)^2 := by
  rw [residualGram, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp [sq]

variable [DecidableEq ι]

/-- The matrix constraint is equivalent to the pointwise squared-error
guarantee together with the independent-noise lower bounds. -/
theorem isWeightCertificate_iff_of_nonneg (hp : ∀ ω, 0 ≤ p ω) :
    IsWeightCertificate p r n l ↔ n ≤ l ∧
      ∀ x : ι → ℝ, (expectation p fun ω => (r ω ⬝ᵥ x)^2) ≤ ∑ i, l i * (x i)^2 := by
  have hG : (residualGram p r).PosSemidef :=
    posSemidef_sum _ fun ω _ => (show (vecMulVec (r ω) (r ω)).PosSemidef from
      by simpa using posSemidef_vecMulVec_self_star (r ω)).smul (hp ω)
  have hsym := (isHermitian_diagonal l).sub hG.isHermitian
  rw [IsWeightCertificate, posSemidef_iff_dotProduct_mulVec, and_iff_right hsym]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  have diag : x ⬝ᵥ diagonal l *ᵥ x = ∑ i, l i * (x i)^2 := by
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [star_trivial, sub_mulVec, dotProduct_sub, diag, residualGram_form, sub_nonneg]

theorem isWeightCertificate_iff (hp : IsProbVec p) :
    IsWeightCertificate p r n l ↔ n ≤ l ∧
      ∀ x : ι → ℝ, (expectation p fun ω => (r ω ⬝ᵥ x)^2) ≤ ∑ i, l i * (x i)^2 :=
  isWeightCertificate_iff_of_nonneg hp.nonneg

/-- Testing the majorant on all vectors suffices for every covariance matrix,
including singular matrices. -/
theorem isWeightCertificate_iff_covariance_of_nonneg (hp : ∀ ω, 0 ≤ p ω) :
    IsWeightCertificate p r n l ↔ n ≤ l ∧ ∀ M : Matrix ι ι ℝ, M.PosSemidef →
      (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) ≤ l ⬝ᵥ M.diag := by
  rw [isWeightCertificate_iff_of_nonneg hp]
  refine and_congr_right fun _ => ⟨fun h M hM => ?_, fun h x => ?_⟩
  · change residualForm p r M ≤ _
    obtain ⟨k, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hM
    rw [map_sum, diag_sum, dotProduct_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [star_trivial, residualForm_rank_one]
    simpa only [dotProduct, diag_apply, vecMulVec_apply, sq] using h (v i)
  · have b := h (vecMulVec x x) (by simpa using posSemidef_vecMulVec_self_star x)
    change residualForm p r _ ≤ _ at b
    rw [residualForm_rank_one] at b
    simpa only [dotProduct, diag_apply, vecMulVec_apply, sq] using b

theorem isWeightCertificate_iff_covariance (hp : IsProbVec p) :
    IsWeightCertificate p r n l ↔ n ≤ l ∧ ∀ M : Matrix ι ι ℝ, M.PosSemidef →
      (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) ≤ l ⬝ᵥ M.diag :=
  isWeightCertificate_iff_covariance_of_nonneg hp.nonneg

/-- A certificate bounds the covariance payoff for each admissible pair. -/
theorem IsWeightCertificate.payoff_le_of_nonneg (h : IsWeightCertificate p r n l) (hp : ∀ ω, 0 ≤ p ω)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : M.diag ≤ d) :
    (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) + n ⬝ᵥ (d - M.diag) ≤ l ⬝ᵥ d := by
  have b := add_le_add ((isWeightCertificate_iff_covariance_of_nonneg hp).mp h |>.2 M hM)
    (dotProduct_le_dotProduct_of_nonneg_right h.1 (sub_nonneg.mpr hd))
  rwa [← dotProduct_add, add_sub_cancel] at b

theorem IsWeightCertificate.payoff_le (h : IsWeightCertificate p r n l) (hp : IsProbVec p)
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {d : ι → ℝ} (hd : M.diag ≤ d) :
    (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) + n ⬝ᵥ (d - M.diag) ≤ l ⬝ᵥ d :=
  IsWeightCertificate.payoff_le_of_nonneg h hp.nonneg hM hd

/-- The maximizing pair exposes a minimizing certificate on the same budget. -/
theorem exists_optimalWeightCertificate_of_nonneg (hp : ∀ ω, 0 ≤ p ω) (r : Ω → ι → ℝ)
    (hn : 0 ≤ n) {D : Set (ι → ℝ)} (cD : Convex ℝ D) (kD : IsCompact D)
    (strict : ∃ d ∈ D, ∀ i, 0 < d i) :
    ∃ m ∈ momentsIn D, ∃ l : ι → ℝ, IsOptimalWeightCertificate D p r n l m.2 ∧
      (expectation p fun ω => r ω ⬝ᵥ m.1 *ᵥ r ω) + n ⬝ᵥ (m.2 - m.1.diag) = l ⬝ᵥ m.2 := by
  obtain ⟨m, hm, k, hk, major, upper, eq⟩ :=
    moment_diagonal_dual (residualForm p r) hn cD kD strict
  refine ⟨m, hm, k, ⟨(isWeightCertificate_iff_covariance_of_nonneg hp).mpr ⟨hk, major⟩,
    hm.2.1, upper, fun z hz => ?_⟩, eq⟩
  exact eq.ge.trans (hz.payoff_le_of_nonneg hp hm.1 hm.2.2)

theorem exists_optimalWeightCertificate (hp : IsProbVec p) (r : Ω → ι → ℝ)
    (hn : 0 ≤ n) {D : Set (ι → ℝ)} (cD : Convex ℝ D) (kD : IsCompact D)
    (strict : ∃ d ∈ D, ∀ i, 0 < d i) :
    ∃ m ∈ momentsIn D, ∃ l : ι → ℝ, IsOptimalWeightCertificate D p r n l m.2 ∧
      (expectation p fun ω => r ω ⬝ᵥ m.1 *ᵥ r ω) + n ⬝ᵥ (m.2 - m.1.diag) = l ⬝ᵥ m.2 :=
  exists_optimalWeightCertificate_of_nonneg hp.nonneg r hn cD kD strict

/-- For exact observations the covariance can spend the entire budget.
Adding unused diagonal variance cannot decrease the positive payoff. -/
theorem exists_residualCertificate (hp : ∀ ω, 0 ≤ p ω) (r : Ω → ι → ℝ)
    {D : Set (ι → ℝ)} (cD : Convex ℝ D) (kD : IsCompact D)
    (strict : ∃ d ∈ D, ∀ i, 0 < d i) :
    ∃ (M : Matrix ι ι ℝ) (l : ι → ℝ), M.PosSemidef ∧
      IsOptimalWeightCertificate D p r 0 l M.diag ∧
      (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) = l ⬝ᵥ M.diag ∧
      ∀ N : Matrix ι ι ℝ, N.PosSemidef → N.diag ∈ D →
        (expectation p fun ω => r ω ⬝ᵥ N *ᵥ r ω) ≤ l ⬝ᵥ M.diag := by
  obtain ⟨m, hm, l, opt, eq⟩ := exists_optimalWeightCertificate_of_nonneg hp r
    (le_refl (0 : ι → ℝ)) cD kD strict
  let K := diagonal (m.2 - m.1.diag)
  have hK : K.PosSemidef := PosSemidef.diagonal fun i => sub_nonneg.mpr (hm.2.2 i)
  have diag : (m.1 + K).diag = m.2 := by rw [diag_add, show K.diag = _ from diag_diagonal _, add_sub_cancel]
  have bound (N : Matrix ι ι ℝ) (hN : N.PosSemidef) (hd : N.diag ∈ D) :
      residualForm p r N ≤ l ⬝ᵥ m.2 :=
    (((isWeightCertificate_iff_covariance_of_nonneg hp).mp opt.1).2 _ hN).trans (opt.2.2.1 _ hd)
  refine ⟨m.1 + K, l, hm.1.add hK, ?_⟩
  rw [diag]
  refine ⟨opt, le_antisymm (bound _ (hm.1.add hK) (diag.symm ▸ hm.2.1)) ?_, bound⟩
  · have hk : 0 ≤ residualForm p r K :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω)
        (by simpa using hK.dotProduct_mulVec_nonneg (r ω))
    rw [zero_dotProduct, add_zero] at eq
    change _ ≤ residualForm p r _
    rw [map_add, ← eq]
    exact le_add_of_nonneg_right hk

/-- A fixed weighting has a price that is attained in the covariance relaxation. -/
theorem weightingCertificate : WeightingCertificate.{u, v} := by
  intro Ω ι _ _ _ p A b W D hp cD kD strict
  let r := fun ω => (A ω : Set ι).indicator (W ω) - b ω
  obtain ⟨M, l, hM, opt, eq, bound⟩ := exists_residualCertificate hp.nonneg r cD kD strict
  refine ⟨M, l, hM, opt, eq, bound, ?_⟩
  · intro x hx
    rw [samplingError_weighting]
    have H := vecMulVec_mem_covariancesIn hx
    exact bound _ H.1 H.2

end WeightedMeans.Statistics.Estimation
