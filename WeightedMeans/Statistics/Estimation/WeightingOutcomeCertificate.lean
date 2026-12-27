module

public import WeightedMeans.Statistics.Estimation.WeightingCertificate
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

@[expose] public section

/-! # Diagonal certificates with repeated independent measurements

Every place in a sampled list receives a fresh noise term, even when two
places name the same population member. Collapsing the extended covariance
onto the original coordinates therefore adds the mean squared weights
coordinatewise, while the signal calculation first aggregates the weights.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory WeightedMeans.Foundations.Decision
  WeightedMeans.Foundations.Probability

universe u v w

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
  [DecidableEq ι] [∀ ω, Fintype (S ω)]

theorem slot_weight_sum {R L : Type*} [CommSemiring R] [Fintype L] (j : L → ι)
    (w : L → R) (x : ι → R) :
    (fun i => ∑ k, if j k = i then w k else 0) ⬝ᵥ x = ∑ k, w k * x (j k) := by
  simp only [dotProduct, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem grouped_weight_sum {L : Type*} [Fintype L] (j : L → ι)
    (w : L → ℝ) (x : ι → ℝ) :
    (fun i => ∑ k, if j k = i then w k else 0) ⬝ᵥ x = ∑ k, w k * x (j k) :=
  slot_weight_sum j w x

omit [Fintype ι] in
theorem outcomeLoad_nonneg {p : Ω → ℝ} (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι)
    (w : (ω : Ω) → S ω → ℝ) : 0 ≤ outcomeLoad p J w := by
  intro i
  refine Finset.sum_nonneg fun ω _ => mul_nonneg (hp.nonneg ω) (Finset.sum_nonneg fun k _ => ?_)
  split <;> positivity

theorem outcomeLoad_dot (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (w : (ω : Ω) → S ω → ℝ) (x : ι → ℝ) :
    outcomeLoad p J w ⬝ᵥ x = expectation p fun ω => ∑ k, (w ω k)^2 * x (J ω k) := by
  unfold dotProduct outcomeLoad expectation
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg (p ω * ·) ?_
  simpa only [dotProduct, Finset.sum_mul] using grouped_weight_sum (J ω) (fun k => (w ω k)^2) x

variable [DecidableEq (Σ ω, S ω)]

/-- A signal together with all its possible readings, indexed by draw and
slot. Each slot has its own noise variance, possibly zero. -/
def slotCovariance (J : (ω : Ω) → S ω → ι) (a : (ω : Ω) → S ω → ℝ)
    (M : Matrix ι ι ℝ) : Matrix (ι ⊕ Σ ω, S ω) (ι ⊕ Σ ω, S ω) ℝ :=
  let F := Sum.elim (id : ι → ι) (fun k : Σ ω, S ω => J k.1 k.2)
  M.submatrix F F + diagonal (Sum.elim 0 fun k => a k.1 k.2)

omit [DecidableEq (Σ ω, S ω)] in
theorem slot_pullback (J : (ω : Ω) → S ω → ι) (ω : Ω) (b : Ω → ι → ℝ)
    (W : (ι ⊕ Σ ω, S ω) → ℝ) (x : ι → ℝ) :
    let u := (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator W - Sum.elim (b ω) 0
    let F := Sum.elim (id : ι → ι) (fun k : Σ ω, S ω => J k.1 k.2)
    let r := (fun i => ∑ k, if J ω k = i then W (.inr ⟨ω, k⟩) else 0) - b ω
    u ⬝ᵥ (x ∘ F) = r ⬝ᵥ x := by
  classical
  intro u F r
  let w := fun (k : S ω) => W (.inr ⟨ω, k⟩)
  have left (i : ι) : u (.inl i) = -b ω i := by
    simp [u, inl_notMem_seenPlaces]
  have right (ω' : Ω) (k : S ω') :
      u (.inr ⟨ω', k⟩) = if ω' = ω then W (.inr ⟨ω', k⟩) else 0 := by
    simp [u, Set.indicator_apply, inr_mem_seenPlaces]
  change _ = ((fun i => ∑ k, if J ω k = i then w k else 0) - b ω) ⬝ᵥ x
  conv_rhs => rw [sub_dotProduct, grouped_weight_sum]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, Function.comp_apply,
    F, Sum.elim_inl, Sum.elim_inr, id_eq, left, right]
  rw [Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
  simp only [ite_eq_left, neg_mul, Finset.sum_neg_distrib, w]
  ring

omit [DecidableEq (Σ ω, S ω)] in
theorem slot_pullback_mulVec (J : (ω : Ω) → S ω → ι) (M : Matrix ι ι ℝ)
    (ω : Ω) (b : Ω → ι → ℝ) (W : (ι ⊕ Σ ω, S ω) → ℝ) :
    let u := (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator W - Sum.elim (b ω) 0
    let F := Sum.elim (id : ι → ι) (fun k : Σ ω, S ω => J k.1 k.2)
    let r := (fun i => ∑ k, if J ω k = i then W (.inr ⟨ω, k⟩) else 0) - b ω
    M.submatrix F F *ᵥ u = (M *ᵥ r) ∘ F := by
  intro u F r
  funext i
  change (M.row (F i) ∘ F) ⬝ᵥ u = M.row (F i) ⬝ᵥ r
  rw [dotProduct_comm _ u, slot_pullback J ω b W, dotProduct_comm]

/-- Projecting the extended covariance calculation onto one draw gives
its scalar cost, including the separate variance of every slot. -/
theorem slotCovariance_form (J : (ω : Ω) → S ω → ι) (a : (ω : Ω) → S ω → ℝ)
    (M : Matrix ι ι ℝ) (ω : Ω) (b : Ω → ι → ℝ) (W : (ι ⊕ Σ ω, S ω) → ℝ) :
    let u := (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator W - Sum.elim (b ω) 0
    u ⬝ᵥ slotCovariance J a M *ᵥ u =
      slotCost (J ω) (b ω) (a ω) (fun k => W (.inr ⟨ω, k⟩)) M := by
  classical
  intro u
  have right (ω' : Ω) (k : S ω') :
      u (.inr ⟨ω', k⟩) = if ω' = ω then W (.inr ⟨ω', k⟩) else 0 := by
    simp [u, Set.indicator_apply, inr_mem_seenPlaces]
  simp only [slotCovariance, slotCost, add_mulVec, dotProduct_add]
  rw [slot_pullback_mulVec J M ω b W, slot_pullback J ω b W]
  refine congrArg (_ + ·) ?_
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Fintype.sum_sigma, right,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
  simp only [ite_eq_left]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The covariance payoff for weights on places is precisely the sum of a
signal payoff in the original population and the price of independent noise. -/
theorem weightingForm_noisyCovariance (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (W : Ω → (ι ⊕ Σ ω, S ω) → ℝ) (m : Matrix ι ι ℝ × (ι → ℝ)) :
    let w := fun (ω : Ω) (k : S ω) => W ω (.inr ⟨ω, k⟩)
    let r := outcomeResidual J b w
    weightingForm p (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0) W
      (noisyCovariance (fun k : Σ ω, S ω => J k.1 k.2) m) =
      (expectation p fun ω => r ω ⬝ᵥ m.1 *ᵥ r ω) + outcomeLoad p J w ⬝ᵥ (m.2 - m.1.diag) := by
  classical
  intro w r
  rw [outcomeLoad_dot, ← expectation_add]
  refine congrArg (expectation p) (funext fun ω => ?_)
  exact slotCovariance_form J (fun ω k => m.2 (J ω k) - m.1.diag (J ω k)) m.1 ω b (W ω)

omit [DecidableEq (Σ ω, S ω)] in
/-- Independent real outcomes attain the same covariance certificate, with
the extra constraint that prices dominate the per-coordinate noise load. -/
theorem weightingOutcomeCertificate : WeightingOutcomeCertificate.{u, v, w} := by
  classical
  intro Ω ι S _ _ _ _ p J b w D hp cD kD strict r n cost
  have hn := outcomeLoad_nonneg hp J w
  obtain ⟨m, hm, l, opt, eq⟩ := exists_optimalWeightCertificate hp r hn cD kD strict
  refine ⟨m.1, m.2, l, hm.1, hm.2.2, opt, eq, ?_, ?_⟩
  · intro N hN a ha hle
    exact (opt.1.payoff_le hp hN hle).trans (opt.2.2.1 a ha)
  intro P hP a ha hle
  let x : ι → ℝ := fun i => ∫ t, t ∂P i
  let s : ι → ℝ := fun i => ∫ t, t ^ 2 ∂P i
  let N := vecMulVec x x
  have hN : N.PosSemidef := by simpa [N] using posSemidef_vecMulVec_self_star x
  have hdiag : N.diag ≤ s := by
    intro i
    have := (hP i).1
    have mem : MemLp (fun t => t) 2 (P i) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (hP i).2
    have v := (variance_eq_sub mem).symm.trans_ge (variance_nonneg _ _)
    change x i * x i ≤ s i
    simpa [x, s, sq, Pi.pow_apply] using sub_nonneg.mp v
  let W : Ω → (ι ⊕ Σ ω, S ω) → ℝ := fun _ => Sum.elim 0 (fun k => w k.1 k.2)
  have e : outcomeError p J b (weighting w) P = cost N s :=
    (outcomeError_weighting p J b W (fun i => (hP i).1) (fun i => (hP i).2)).trans
      (weightingForm_noisyCovariance p J b W (N, s))
  have hl : 0 ≤ l := hn.trans opt.1.1
  rw [e]
  exact (opt.1.payoff_le hp hN hdiag).trans
    ((dotProduct_le_dotProduct_of_nonneg_left hle hl).trans (opt.2.2.1 a ha))

end WeightedMeans.Statistics.Estimation
