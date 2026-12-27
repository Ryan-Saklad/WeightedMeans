module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanForms
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-! # The covariance lower bound survives replication

The empirical target averages the noise of all copies. If there are `s`
slots and `n` copies, subtracting this average reduces the diagonal
quadratic form by at most an `s/n` fraction. The proof allows the exact
predictor to optimize its weights separately for each tag assignment.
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
  {D : Set (ι → ℝ)} {m : Matrix ι ι ℝ × (ι → ℝ)}

/-- Each copy has one shared site effect and one independent innovation. -/
def copyCov (n : ℕ) (m : Matrix ι ι ℝ × (ι → ℝ)) : Matrix (ι × Fin n) (ι × Fin n) ℝ :=
  m.1.submatrix Prod.fst Prod.fst + diagonal fun z => m.2 z.1 - m.1 z.1 z.1

omit [Fintype ι] in
theorem copyCov_psd (n : ℕ) (hm : m ∈ momentsIn D) : (copyCov n m).PosSemidef :=
  (hm.1.submatrix _).add (PosSemidef.diagonal fun z => sub_nonneg.mpr (hm.2.2 z.1))

omit [Fintype ι] in
theorem copyCov_diag (m : Matrix ι ι ℝ × (ι → ℝ)) (z : ι × Fin n) :
    copyCov n m z z = m.2 z.1 := by
  simp [copyCov]

variable [NeZero n]

/-- The effect of subtracting any common offset from a sparse row. -/
theorem sparse_squares (a : L → Fin n) (u : Fin n → ℝ)
    (hu : ∀ r, r ∉ Finset.univ.image a → u r = 0) (c : ℝ) :
    (1 - (Fintype.card L : ℝ) / n) * ∑ r, u r ^ 2 ≤ ∑ r, (u r - c) ^ 2 := by
  let T := Finset.univ.image a
  have hc : (T.card : ℝ) ≤ Fintype.card L := by
    exact_mod_cast (show T.card ≤ Fintype.card L from Finset.card_image_le.trans
      (le_of_eq Finset.card_univ))
  have cs : (∑ r, u r) ^ 2 ≤ (Fintype.card L : ℝ) * ∑ r, u r ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun r _ hr => hu r hr)]
    refine (sq_sum_le_card_mul_sum_sq (s := T) (f := u)).trans ?_
    exact mul_le_mul hc
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have exp : ∑ r, (u r - c) ^ 2 =
      (∑ r, u r ^ 2) - 2 * c * ∑ r, u r + n * c ^ 2 := by
    simp_rw [show ∀ r, (u r - c) ^ 2 = u r ^ 2 - 2 * c * u r + c ^ 2 from fun _ => by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [exp]
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [← mul_assoc, mul_sub, mul_one, mul_div_cancel₀ _ hn.ne']
  nlinarith only [cs, sq_nonneg ((n : ℝ) * c - ∑ r, u r)]

theorem copy_noise (J : L → ι) (a : L → Fin n) (W : ι × Fin n → ℝ)
    (b δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    let w := (observed J a : Set (ι × Fin n)).indicator W
    (1 - (Fintype.card L : ℝ) / n) * (∑ z, w z ^ 2 * δ z.1) ≤
      ∑ z, (w - target (n := n) b) z ^ 2 * δ z.1 := by
  intro w
  have hz (i : ι) (r : Fin n) (hr : r ∉ Finset.univ.image a) : w (i, r) = 0 := by
    refine Set.indicator_of_notMem ?_ _
    intro h
    obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
    exact hr (Finset.mem_image.mpr ⟨l, hl, congrArg Prod.snd he⟩)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply, target, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sparse_squares a (fun r => w (i, r)) (hz i) (b i / n)) (hδ i)

omit [Fintype ι] [NeZero n] in
theorem sum_observed (J : L → ι) {a : L → Fin n} (ha : Function.Injective a)
    (F : ι × Fin n → ℝ) :
    ∑ z ∈ observed J a, F z = ∑ l, F (J l, a l) := by
  refine Finset.sum_image ?_
  exact fun i _ j _ h => ha (congrArg Prod.snd h)

theorem copy_form (hm : m ∈ momentsIn D) (J : L → ι) {a : L → Fin n}
    (ha : Function.Injective a) (b : ι → ℝ) (W : ι × Fin n → ℝ) :
    let u := (observed J a : Set (ι × Fin n)).indicator W - target (n := n) b
    (1 - (Fintype.card L : ℝ) / n) * criterion m J b (fun l => W (J l, a l)) ≤
      u ⬝ᵥ copyCov n m *ᵥ u := by
  let δ (i : ι) := m.2 i - m.1 i i
  let w := (observed J a : Set (ι × Fin n)).indicator W
  let v := pooled J (fun l => W (J l, a l)) b
  have act (x : ι → ℝ) : ∑ z, (w - target (n := n) b) z * x z.1 = v ⬝ᵥ x := by
    change (w - target (n := n) b) ⬝ᵥ (fun z => x z.1) = pooled J (fun l => W (J l, a l)) b ⬝ᵥ x
    rw [pooled_dot, sub_dotProduct, indicator_dotProduct, sum_observed J ha]
    congr 1
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    simp only [target, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have tags : ∑ z, w z ^ 2 * δ z.1 = ∑ l, W (J l, a l) ^ 2 * δ (J l) := by
    refine Eq.trans ?_ (sum_observed J ha fun z => W z ^ 2 * δ z.1)
    simp [w, Set.indicator_apply, ite_pow, ite_mul, Finset.sum_ite_mem]
  have hδ (i : ι) : 0 ≤ δ i := sub_nonneg.mpr (hm.2.2 i)
  have diagonal := copy_noise J a W b δ hδ
  dsimp only at diagonal
  rw [tags] at diagonal
  have hshared : 0 ≤ v ⬝ᵥ m.1 *ᵥ v := by simpa only [star_trivial] using hm.1.dotProduct_mulVec_nonneg v
  refine le_trans ?_ (split_form m.1 Prod.fst (fun z => δ z.1) (w - target (n := n) b) v act).symm.le
  rw [criterion, mul_add]
  refine add_le_add ?_ diagonal
  exact mul_le_of_le_one_left hshared (sub_le_self _ (by positivity))

end Replication

end WeightedMeans.Statistics.Estimation.EuclideanMean
