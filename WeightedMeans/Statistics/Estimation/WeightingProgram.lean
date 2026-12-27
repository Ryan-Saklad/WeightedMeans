module

public import WeightedMeans.Statistics.Estimation.WeightingOutcomeCertificate
import Mathlib.Tactic

@[expose] public section

/-! # Joint optimization of real weights and diagonal certificates

The covariance saddles supply the weights and an adverse covariance.
The fixed-weight certificate theorem supplies a price. The same price is
optimal for the adverse covariance, because its upper bound there agrees
with what the best linear predictor pays.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

variable {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
  {p : Ω → ℝ}

/-- On every covariance the best linear prediction costs at most any
particular weighting. -/
theorem expectedResidual_le_weightingForm (hp : IsProbVec p)
    (A : Ω → Finset ι) (b W : Ω → ι → ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    (expectation p fun ω => linearResidual M (A ω) (b ω)) ≤ weightingForm p A b W M := by
  refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp.nonneg ω)
  refine ciInf_le ⟨0, ?_⟩ (W ω)
  rintro _ ⟨y, rfl⟩
  simpa using hM.dotProduct_mulVec_nonneg ((A ω : Set ι).indicator y - b ω)

theorem move_certificate [DecidableEq ι] {D : Set (ι → ℝ)}
    {r : Ω → ι → ℝ} {n l d a : ι → ℝ} {V : ℝ}
    (opt : IsOptimalWeightCertificate D p r n l d) (ha : a ∈ D)
    (upper : l ⬝ᵥ d ≤ V) (lower : ∀ k, IsWeightCertificate p r n k → V ≤ k ⬝ᵥ a) :
    IsOptimalWeightCertificate D p r n l a ∧ V = l ⬝ᵥ a := by
  have left := lower l opt.1
  have right := (opt.2.2.1 _ ha).trans upper
  exact ⟨⟨opt.1, ha, fun x hx => (opt.2.2.1 _ hx).trans (upper.trans left),
    fun k hk => right.trans (lower k hk)⟩, left.antisymm right⟩

/-- The least diagonal guarantee equals the largest mean residual. -/
theorem weightingProgram : WeightingProgram.{u, v} := by
  intro Ω ι _ _ _ p A b D hp cD kD strict r R
  obtain ⟨a, ha, pos⟩ := strict
  have ne : (covariancesIn D).Nonempty :=
    ⟨diagonal a, PosSemidef.diagonal fun i => (pos i).le, by simpa using ha⟩
  obtain ⟨W, M, hM, best⟩ := exists_weights_le_linearResidual hp.nonneg ne
    (convex_covariancesIn cD) (isCompact_covariancesIn kD) (fun _ h => h.1) A b
  obtain ⟨N, l, hN, opt, eq, -, -⟩ := weightingCertificate p A b W D hp cD kD ⟨a, ha, pos⟩
  have lower (w : Ω → ι → ℝ) (k : ι → ℝ) (hk : IsWeightCertificate p (r w) 0 k) :
      R M ≤ k ⬝ᵥ M.diag :=
    (expectedResidual_le_weightingForm hp A b w hM.1).trans
      (((isWeightCertificate_iff_covariance hp).mp hk).2 _ hM.1)
  have upper : l ⬝ᵥ N.diag ≤ R M := eq.ge.trans (best N ⟨hN, opt.2.1⟩)
  obtain ⟨optM, value⟩ := move_certificate opt hM.2 upper (lower W)
  refine ⟨W, M, l, hM.1, optM, value, ?_, fun w k hk => value.ge.trans (lower w k hk)⟩
  intro P hP hd
  exact (expectedResidual_le_weightingForm hp A b W hP).trans
    ((best P ⟨hP, hd⟩).trans_eq value)

section Outcomes

variable {S : Ω → Type w} [∀ ω, Fintype (S ω)] [DecidableEq ι] [DecidableEq (Σ ω, S ω)]

/-- The best linear prediction under the extended covariance is a lower
bound on the signal and noise payoff of every choice of list weights. -/
theorem expectedResidual_le_outcomePayoff (hp : IsProbVec p)
    (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (w : (ω : Ω) → S ω → ℝ)
    {D : Set (ι → ℝ)} {m : Matrix ι ι ℝ × (ι → ℝ)} (hm : m ∈ momentsIn D) :
    let J' := fun k : (Σ ω, S ω) => J k.1 k.2
    let r := outcomeResidual J b w
    (expectation p fun ω => linearResidual (noisyCovariance J' m)
      (seenPlaces ι S ω) (Sum.elim (b ω) 0)) ≤
      (expectation p fun ω => r ω ⬝ᵥ m.1 *ᵥ r ω) + outcomeLoad p J w ⬝ᵥ (m.2 - m.1.diag) := by
  intro J' r
  let W : Ω → (ι ⊕ Σ ω, S ω) → ℝ := fun _ => Sum.elim 0 (fun k => w k.1 k.2)
  exact (expectedResidual_le_weightingForm hp (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0)
    W (posSemidef_noisyCovariance J' hm)).trans_eq (weightingForm_noisyCovariance p J b W m)

end Outcomes

/-- One feasible covariance and second-moment list makes every competing
weighting pay at least the best joint diagonal guarantee. -/
theorem weightingOutcomeProgram : WeightingOutcomeProgram.{u, v, w} := by
  classical
  intro Ω ι S _ _ _ _ p J b D hp cD kD strict r n cost
  obtain ⟨a, ha, pos⟩ := strict
  let J' := fun k : (Σ ω, S ω) => J k.1 k.2
  let A := seenPlaces ι S
  let B := fun ω => Sum.elim (b ω) (0 : (Σ ω, S ω) → ℝ)
  have ne : ((0, a) : Matrix ι ι ℝ × (ι → ℝ)) ∈ momentsIn D :=
    ⟨PosSemidef.zero, ha, fun i => (pos i).le⟩
  obtain ⟨W, _, ⟨m, hm, rfl⟩, best⟩ := exists_weights_le_linearResidual hp.nonneg
    (S := noisyCovariance J' '' momentsIn D) ⟨_, _, ne, rfl⟩
    ((convex_momentsIn cD).is_linear_image (isLinearMap_noisyCovariance J'))
    ((isCompact_momentsIn kD).image (continuous_noisyCovariance J'))
    (by rintro _ ⟨z, hz, rfl⟩; exact posSemidef_noisyCovariance J' hz) A B
  let w := fun (ω : Ω) (i : S ω) => W ω (.inr ⟨ω, i⟩)
  let V := expectation p fun ω => linearResidual (noisyCovariance J' m) (A ω) (B ω)
  have upper (z) (hz : z ∈ momentsIn D) : cost w z.1 z.2 ≤ V :=
    (weightingForm_noisyCovariance p J b W z).ge.trans (best _ ⟨z, hz, rfl⟩)
  have lower (w') : V ≤ cost w' m.1 m.2 := expectedResidual_le_outcomePayoff hp J b w' hm
  have price (w' k) (hk : IsWeightCertificate p (r w') (n w') k) : V ≤ k ⬝ᵥ m.2 :=
    (lower w').trans (hk.payoff_le hp hm.1 hm.2.2)
  obtain ⟨N, d, l, hN, hNd, opt, eq, -, -⟩ :=
    weightingOutcomeCertificate p J b w D hp cD kD ⟨a, ha, pos⟩
  have support : l ⬝ᵥ d ≤ V := eq.ge.trans (upper (N, d) ⟨hN, opt.2.1, hNd⟩)
  obtain ⟨optM, value⟩ := move_certificate opt hm.2.1 support (price w)
  refine ⟨w, m.1, m.2, l, hm.1, hm.2.2, optM, ?_, fun w' => value.ge.trans (lower w'),
    fun P hP e he hPe => (upper (P,e) ⟨hP,he,hPe⟩).trans_eq value,
    fun w' k hk => value.ge.trans (price w' k hk)⟩
  exact ((upper m hm).antisymm (lower w)).trans value

end WeightedMeans.Statistics.Estimation
