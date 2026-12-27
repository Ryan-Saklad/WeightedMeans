module

public import WeightedMeans.Statistics.Estimation.WeightingPhaseMoments
public import WeightedMeans.Statistics.Estimation.WeightingComplexComponents
import Mathlib.Tactic

@[expose] public section

/-! # Complex weights from real linear estimators

Averaging a real linear predictor with its quarter-turn conjugate projects
each two-by-two block to a complex multiplication. Squared bias is convex.
The sum of squared entries in each block bounds twice the squared modulus
of its projected coefficient. These two inequalities control arbitrary
complex means and independent noise simultaneously.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix Finset

namespace ComplexDesign

variable {ι Λ S : Type*}

abbrev Index (ι Λ : Type*) := (ι × Bool) ⊕ (Λ × Bool)

/-- Both real components of precisely the slots selected by `e`. -/
def seen (ι : Type*) [Fintype S] (e : S ↪ Λ) : Finset (Index ι Λ) :=
  univ.map ⟨fun l : S × Bool => .inr (e l.1, l.2), by
    rintro ⟨l, d⟩ ⟨l', d'⟩ h
    simpa using h⟩

theorem mem_seen [Fintype S] (e : S ↪ Λ) (l : S) (d : Bool) :
    (.inr (e l, d) : Index ι Λ) ∈ seen ι e :=
  mem_map.mpr ⟨(l, d), mem_univ _, rfl⟩

/-- The two real rows of the error, before projection to a complex weighting. -/
def realError [Fintype ι] [Fintype S] (J : S → ι) (b : ι → ℂ)
    (W : Bool → S × Bool → ℝ) (x : ι → ℂ) (d : Bool) : ℝ :=
  (∑ l, W d l * coordinates (x ∘ J) l) - complexPart (∑ i, b i * x i) d

/-- Projection of one two-by-two real block onto complex multiplication. -/
def project (W : Bool → S × Bool → ℝ) (l : S) : ℂ :=
  ⟨(W false (l, false) + W true (l, true)) / 2, (W true (l, false) - W false (l, true)) / 2⟩

theorem project_norm_le (W : Bool → S × Bool → ℝ) (l : S) :
    ‖project W l‖ ^ 2 ≤ ∑ d, ∑ t, W d (l, t) ^ 2 / 2 := by
  simp [project, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (W false (l, false) - W true (l, true)),
    sq_nonneg (W true (l, false) + W false (l, true))]

theorem projected_bias [Fintype ι] [Fintype S] (J : S → ι) (b : ι → ℂ)
    (W : Bool → S × Bool → ℝ) (x : ι → ℂ) :
    ‖∑ l, project W l * x (J l) - ∑ i, b i * x i‖ ^ 2 ≤
      ∑ d, (realError J b W x d ^ 2 + realError J b W (turn x) d ^ 2) / 2 := by
  let z := ∑ l, project W l * x (J l) - ∑ i, b i * x i
  have rot : (∑ i, b i * turn x i) = Complex.I * ∑ i, b i * x i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold turn; ring
  have block (l : S) :
      2 * (project W l * x (J l)).re =
        (∑ t, W false (l, t) * coordinates (x ∘ J) (l, t)) +
        (∑ t, W true (l, t) * coordinates (turn x ∘ J) (l, t)) ∧
      2 * (project W l * x (J l)).im =
        (∑ t, W true (l, t) * coordinates (x ∘ J) (l, t)) -
        (∑ t, W false (l, t) * coordinates (turn x ∘ J) (l, t)) := by
    simp [project, coordinates, complexPart, turn]
    constructor <;> ring
  have re : 2 * z.re = realError J b W x false + realError J b W (turn x) true := by
    unfold z realError
    rw [Complex.sub_re, mul_sub, Complex.re_sum, mul_sum, rot]
    simp only [fun l => (block l).1, sum_add_distrib, Fintype.sum_prod_type, complexPart,
      Bool.false_eq_true, ↓reduceIte, Complex.I_mul_im]
    ring
  have im : 2 * z.im = realError J b W x true - realError J b W (turn x) false := by
    unfold z realError
    rw [Complex.sub_im, mul_sub, Complex.im_sum, mul_sum, rot]
    simp only [fun l => (block l).2, sum_sub_distrib, Fintype.sum_prod_type, complexPart,
      Bool.false_eq_true, ↓reduceIte, Complex.I_mul_re]
    ring
  change ‖z‖ ^ 2 ≤ _
  rw [Complex.sq_norm, Complex.normSq_apply, Fintype.sum_bool]
  have sqr := congrArg (fun a : ℝ => a ^ 2) re
  have sqi := congrArg (fun a : ℝ => a ^ 2) im
  nlinarith [sq_nonneg (realError J b W x false - realError J b W (turn x) true),
    sq_nonneg (realError J b W x true + realError J b W (turn x) false)]

variable [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] [Fintype S]

/-- Restriction to the two columns corresponding to one observed slot. -/
def restrictRows (e : S ↪ Λ) (W : Bool → Index ι Λ → ℝ) (d : Bool) (k : S × Bool) : ℝ :=
  W d (.inr (e k.1, k.2))

def discrepancy (e : S ↪ Λ) (b : ι → ℂ) (W : Bool → Index ι Λ → ℝ) (d : Bool) : Index ι Λ → ℝ :=
  (seen ι e : Set (Index ι Λ)).indicator (W d) - Sum.elim (row b d) 0

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ] in
private theorem discrepancy_left (e : S ↪ Λ) (b : ι → ℂ)
    (W : Bool → Index ι Λ → ℝ) (d : Bool) (k : ι × Bool) :
    discrepancy e b W d (.inl k) = -row b d k := by
  simp [discrepancy, seen]

omit [Fintype ι] [DecidableEq ι] in
private theorem discrepancy_sum (e : S ↪ Λ) (b : ι → ℂ)
    (W : Bool → Index ι Λ → ℝ) (d : Bool) (f : Λ × Bool → ℝ → ℝ) (hf : ∀ l, f l 0 = 0) :
    ∑ l, f l (discrepancy e b W d (.inr l)) =
      ∑ l : S × Bool, f (e l.1, l.2) (restrictRows e W d l) := by
  let e' : S × Bool ↪ Λ × Bool := ⟨fun l => (e l.1, l.2), by
    rintro ⟨l, t⟩ ⟨l', t'⟩ h
    simpa using h⟩
  have sel (l : Λ × Bool) : (.inr l : Index ι Λ) ∈ seen ι e ↔ l ∈ univ.map e' := by
    simp [seen, e']
    rfl
  have eq (l : Λ × Bool) :
      f l (discrepancy e b W d (.inr l)) =
        if l ∈ univ.map e' then f l (W d (.inr l)) else 0 := by
    by_cases h : l ∈ univ.map e' <;> simp [discrepancy, sel, h, hf]
  simp_rw [eq]
  rw [sum_ite_mem, univ_inter, sum_map]
  rfl

private theorem form_one_turn (J : Λ → ι) (e : S ↪ Λ) (b : ι → ℂ)
    (W : Bool → Index ι Λ → ℝ) (d : Bool) (x : ι → ℂ) (s : ι → ℝ) :
    discrepancy e b W d ⬝ᵥ noisyCovariance (liftIndices J)
      (vecMulVec (coordinates x) (coordinates x), halfRadii s) *ᵥ discrepancy e b W d =
      realError (J ∘ e) b (restrictRows e W) x d ^ 2 +
        ∑ l : S × Bool, restrictRows e W d l ^ 2 *
          (s (J (e l.1)) / 2 - complexPart (x (J (e l.1))) l.2 ^ 2) := by
  rw [form_noisyCovariance, discrepancy_sum e b W d
    (fun l a => a * coordinates x (liftIndices J l)) (by simp),
    discrepancy_sum e b W d
      (fun l a => a ^ 2 * (halfRadii s (liftIndices J l) - coordinates x (liftIndices J l) ^ 2))
      (by simp)]
  simp only [discrepancy_left, neg_mul, sum_neg_distrib, sum_row, realError]
  rw [neg_add_eq_sub]
  rfl

theorem form_draw_row (J : Λ → ι) (e : S ↪ Λ) (b : ι → ℂ)
    (W : Bool → Index ι Λ → ℝ) (d : Bool) (x : ι → ℂ) (s : ι → ℝ) :
    discrepancy e b W d ⬝ᵥ noisyCovariance (liftIndices J)
      (populationMoments x s) *ᵥ discrepancy e b W d =
      (realError (J ∘ e) b (restrictRows e W) x d ^ 2 +
       realError (J ∘ e) b (restrictRows e W) (turn x) d ^ 2) / 2 +
      ∑ l, (∑ t, restrictRows e W d (l, t) ^ 2 / 2) *
        (s (J (e l)) - ‖x (J (e l))‖ ^ 2) := by
  have decomp : populationMoments x s = (1 / 2 : ℝ) •
      (vecMulVec (coordinates x) (coordinates x), halfRadii s) + (1 / 2 : ℝ) •
        (vecMulVec (coordinates (turn x)) (coordinates (turn x)), halfRadii s) := by
    apply Prod.ext
    · rfl
    · ext k
      change halfRadii s k = (1 / 2) * halfRadii s k + (1 / 2) * halfRadii s k
      ring
  have lin := isLinearMap_noisyCovariance (liftIndices J)
  rw [decomp, lin.map_add, lin.map_smul, lin.map_smul]
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, form_one_turn]
  have aux (a b c d : ℝ) :
      1 / 2 * (a + b) + 1 / 2 * (c + d) = (a + c) / 2 + (b + d) / 2 := by ring
  rw [aux]
  congr 1
  rw [← sum_add_distrib, Finset.sum_div, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  simp [complexPart, turn, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The projected estimator pays at most the real covariance form. Its
coefficients depend only on the observed blocks, independently of the
population, the variance bounds and the nuisance covariance. -/
theorem projected_loss_le (J : Λ → ι) (e : S ↪ Λ) (b : ι → ℂ)
    (W : Bool → Index ι Λ → ℝ) (x : ι → ℂ) (s : ι → ℝ) (h : ∀ i, ‖x i‖ ^ 2 ≤ s i) :
    ‖∑ l, project (restrictRows e W) l * x (J (e l)) - ∑ i, b i * x i‖ ^ 2 +
      (∑ l, ‖project (restrictRows e W) l‖ ^ 2 * (s (J (e l)) - ‖x (J (e l))‖ ^ 2)) ≤
        ∑ d, discrepancy e b W d ⬝ᵥ noisyCovariance (liftIndices J)
          (populationMoments x s) *ᵥ discrepancy e b W d := by
  simp_rw [form_draw_row, sum_add_distrib]
  refine add_le_add (projected_bias (J ∘ e) b _ x) ?_
  rw [sum_comm (s := (univ : Finset Bool))]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (project_norm_le _ l) (sub_nonneg.mpr (h _))

end ComplexDesign

end WeightedMeans.Statistics.Estimation
