module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanReplicas

@[expose] public section

/-! # Separating shared means and independent slot noise

Pooling the slot coefficients at each population unit gives the quadratic
form of the shared component. The remaining diagonal form records one
independent variance for each slot, even if several slots use the same site.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace Replication

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} {k n : ℕ}

variable {L : Type*} [Fintype L] [Fintype ι] [DecidableEq ι]

/-- The net coefficient of each population mean after pooling all its slots. -/
def pooled (J : L → ι) (a : L → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  (∑ l, if J l = i then a l else 0) - b i

theorem pooled_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : L → ι) (a : L → ℝ) (b : ι → ℝ) (x : ι → E) :
    ∑ i, pooled J a b i • x i = ∑ l, a l • x (J l) - ∑ i, b i • x i := by
  simp only [pooled, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem pooled_dot (J : L → ι) (a : L → ℝ) (b x : ι → ℝ) :
    pooled J a b ⬝ᵥ x = ∑ l, a l * x (J l) - ∑ i, b i * x i :=
  pooled_sum J a b x

omit [DecidableEq ι] in
/-- A submatrix formed by collecting the same unit more than once can be
evaluated by any vector which has the same action on unit values. -/
theorem split_form [DecidableEq L] (M : Matrix ι ι ℝ) (F : L → ι) (d u : L → ℝ) (v : ι → ℝ)
    (h : ∀ x : ι → ℝ, ∑ z, u z * x (F z) = v ⬝ᵥ x) :
    u ⬝ᵥ (M.submatrix F F + diagonal d) *ᵥ u =
      v ⬝ᵥ M *ᵥ v + ∑ z, u z ^ 2 * d z := by
  have eq (z : L) : (M.submatrix F F *ᵥ u) z = (M *ᵥ v) (F z) := by
    rw [mulVec, dotProduct_comm]
    exact (h (M (F z))).trans (dotProduct_comm _ _)
  rw [add_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, eq]
    exact h (M *ᵥ v)
  · simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring


/-- Mean and variance contributions to a weighted prediction. -/
def criterion (m : Matrix ι ι ℝ × (ι → ℝ)) (J : L → ι) (b : ι → ℝ) (a : L → ℝ) : ℝ :=
  pooled J a b ⬝ᵥ m.1 *ᵥ pooled J a b +
    ∑ l, a l ^ 2 * (m.2 (J l) - m.1 (J l) (J l))

variable [Fintype Ω] [∀ ω, Fintype (S ω)] [DecidableEq (Σ ω, S ω)]

/-- Each enlarged slot remembers the draw it belongs to. -/
abbrev allSites (J : (ω : Ω) → S ω → ι) (l : Σ ω, S ω) : ι := J l.1 l.2

/-- The quadratic form of the scalar outcome relaxation in a single draw. -/
theorem noisy_form (m : Matrix ι ι ℝ × (ι → ℝ)) (J : (ω : Ω) → S ω → ι)
    (b : ι → ℝ) (ω : Ω) (W : ι ⊕ (Σ ω, S ω) → ℝ) :
    let u := (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator W - Sum.elim b 0
    u ⬝ᵥ noisyCovariance (allSites J) m *ᵥ u =
      criterion m (J ω) b (fun l => W (.inr ⟨ω, l⟩)) := by
  classical
  let u := (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator W - Sum.elim b 0
  let v := pooled (J ω) (fun l => W (.inr ⟨ω, l⟩)) b
  have left (i : ι) : u (.inl i) = -b i := by
    simp [u, inl_notMem_seenPlaces]
  have right (ω' : Ω) (l : S ω') :
      u (.inr ⟨ω', l⟩) = if ω' = ω then W (.inr ⟨ω', l⟩) else 0 := by
    simp [u, Set.indicator_apply, inr_mem_seenPlaces]
  have act (x : ι → ℝ) : ∑ z, u z * x (Sum.elim id (allSites J) z) = v ⬝ᵥ x := by
    simp only [v, pooled_dot, Fintype.sum_sum_type, Fintype.sum_sigma, left, right,
      Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
    simp [allSites, sub_eq_add_neg, add_comm]
  refine (split_form m.1 (Sum.elim id (allSites J))
    (Sum.elim 0 fun l => m.2 (allSites J l) - m.1 (allSites J l) (allSites J l)) u v act).trans ?_
  simp only [criterion, v, Fintype.sum_sum_type, Fintype.sum_sigma, left, right,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
  simp [allSites]

/-- The minimum of the one-draw scalar outcome relaxation. -/
abbrev residual (m : Matrix ι ι ℝ × (ι → ℝ)) (J : (ω : Ω) → S ω → ι)
    (ω : Ω) (b : ι → ℝ) : ℝ :=
  linearResidual (noisyCovariance (allSites J) m) (seenPlaces ι S ω) (Sum.elim b 0)

omit [DecidableEq ι] in
theorem nonnegative {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (A : Finset ι) (b : ι → ℝ) :
    0 ≤ linearResidual M A b := by
  obtain ⟨w, hw⟩ := exists_normal_equations hM A b
  rw [linearResidual_eq hM hw]
  simpa using hM.dotProduct_mulVec_nonneg ((A : Set ι).indicator w - b)

variable {D : Set (ι → ℝ)} {m : Matrix ι ι ℝ × (ι → ℝ)}

theorem residual_nonnegative (hm : m ∈ momentsIn D) (J : (ω : Ω) → S ω → ι)
    (ω : Ω) (b : ι → ℝ) : 0 ≤ residual m J ω b :=
  nonnegative (posSemidef_noisyCovariance _ hm) _ _

theorem residual_le (hm : m ∈ momentsIn D) (J : (ω : Ω) → S ω → ι)
    (ω : Ω) (b : ι → ℝ) (a : S ω → ℝ) :
    residual m J ω b ≤ criterion m (J ω) b a := by
  let e (l : S ω) : ι ⊕ (Σ t, S t) := .inr ⟨ω, l⟩
  have inj : Function.Injective e := by intro i j h; simpa [e] using h
  let W := Function.extend e a (0 : ι ⊕ (Σ t, S t) → ℝ)
  have ha : (fun l => W (.inr ⟨ω, l⟩)) = a := funext fun l => inj.extend_apply _ _ l
  rw [← ha, ← noisy_form]
  unfold residual linearResidual
  refine ciInf_le ?_ W
  refine ⟨0, ?_⟩
  rintro _ ⟨w, rfl⟩
  simpa only [star_trivial] using (posSemidef_noisyCovariance (allSites J) hm).dotProduct_mulVec_nonneg
    ((seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator w - Sum.elim b 0)

end Replication

end WeightedMeans.Statistics.Estimation.EuclideanMean
