module

public import WeightedMeans.Foundations.Probability.Coupling
public import WeightedMeans.Foundations.Probability.RowNormalized

@[expose] public section

/-! # Products of finite laws

`tensor p r = ∏ i, p i (r i)` is the law of independent coordinates with
coordinate laws `p i`; the iid law of `n` draws from `p` is
`tensor (fun _ : Fin n => p)`. Its total mass is the product of the
coordinate masses (`tensor_sum`), so a product of probability vectors is a
probability vector (`isProbVec_tensor`). Changing the coordinates one at a
time bounds the total variation of two products by the sum of the coordinate
total variations (`tv_tensor_le`), and attaching a common independent
coordinate leaves total variation unchanged (`tv_common_factor`). -/

namespace WeightedMeans.Foundations.Probability

noncomputable section

/-- The product law of independent coordinates with laws `p i`. -/
def tensor {I : Type*} {V : I → Type*} [Fintype I] (p : (i : I) → V i → ℝ) (r : ∀ i, V i) :
    ℝ :=
  ∏ i, p i (r i)

/-- The iid product written with a constant family. -/
theorem tensor_const {I W : Type*} [Fintype I] (p : W → ℝ) (r : I → W) :
    tensor (fun _ : I => p) r = ∏ i, p (r i) := rfl

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)]

theorem tensor_sum (p : (i : I) → V i → ℝ) :
    ∑ r, tensor p r = ∏ i, ∑ a, p i a := by
  rw [Fintype.prod_sum]
  rfl

omit [DecidableEq I] [∀ i, Fintype (V i)] in
theorem tensor_nonneg (p : (i : I) → V i → ℝ) (nonneg : ∀ i a, 0 ≤ p i a) :
    ∀ r, 0 ≤ tensor p r :=
  fun r => Finset.prod_nonneg fun i _ => nonneg i (r i)

theorem tensor_normalized (p : (i : I) → V i → ℝ) (norm : IsRowNormalized p) :
    ∑ r, tensor p r = 1 := by rw [tensor_sum]; simp [norm.sum_eq_one]

/-- A product of probability vectors is a probability vector. -/
theorem isProbVec_tensor {p : (i : I) → V i → ℝ} (h : ∀ i, IsProbVec (p i)) :
    IsProbVec (tensor p) :=
  ⟨tensor_nonneg p fun i => (h i).nonneg, tensor_normalized p fun i => (h i).sum_eq_one⟩

omit [∀ i, Fintype (V i)] in
private theorem tensor_split (p : (i : I) → V i → ℝ) (r : ∀ i, V i) (i : I) :
    tensor p r = p i (r i) * ∏ j ∈ Finset.univ.erase i, p j (r j) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

private theorem single_tensor_tv {p q : (i : I) → V i → ℝ} (i : I)
    (nonneg : ∀ j, IsProbVec (p j))
    (same : ∀ j, j ≠ i → p j = q j) :
    totalVariation (tensor p) (tensor q) = totalVariation (p i) (q i) := by
  have norm : ∀ j, ∑ a, p j a = 1 := fun j => (nonneg j).sum_eq_one
  replace nonneg : ∀ j a, 0 ≤ p j a := fun j => (nonneg j).nonneg
  let W := Function.update p i (fun a : V i => |p i a - q i a|)
  have atom (r : ∀ j, V j) : |tensor p r - tensor q r| = tensor W r := by
    have factors :
        (∏ j ∈ Finset.univ.erase i, q j (r j)) = ∏ j ∈ Finset.univ.erase i, p j (r j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [← same j (Finset.mem_erase.mp hj).1]
    have repaired :
        (∏ j ∈ Finset.univ.erase i, W j (r j)) = ∏ j ∈ Finset.univ.erase i, p j (r j) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [W, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have rest : 0 ≤ ∏ j ∈ Finset.univ.erase i, p j (r j) :=
      Finset.prod_nonneg fun j _ => nonneg j (r j)
    rw [tensor_split p r i, tensor_split q r i, tensor_split W r i, factors, repaired,
      ← sub_mul, abs_mul, abs_of_nonneg rest]
    simp [W]
  simp only [totalVariation, atom, tensor_sum]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [W]
  · intro j _ h
    simp [W, Function.update_of_ne h, norm]
  · simp

/-- The coordinate marginal of a product: the mass of `r i = a` under `tensor p` is
`p i a` times the total masses of the other coordinates. -/
theorem pushMass_eval_tensor_eq_mul_prod [∀ i, DecidableEq (V i)] (p : (i : I) → V i → ℝ)
    (i : I) (a : V i) :
    pushMass (fun r : (∀ j, V j) => r i) (tensor p) a =
      p i a * ∏ j ∈ Finset.univ.erase i, ∑ b, p j b := by
  let q := Function.update p i (fun b => if b = a then p i b else 0)
  have atom (r : ∀ j, V j) : tensor q r = if r i = a then tensor p r else 0 := by
    rw [tensor_split q r i, tensor_split p r i]
    have same : (∏ j ∈ Finset.univ.erase i, q j (r j)) = ∏ j ∈ Finset.univ.erase i, p j (r j) :=
      Finset.prod_congr rfl fun j hj => by
        simp [q, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [same]
    by_cases h : r i = a <;> simp [q, h]
  unfold pushMass
  simp_rw [← atom]
  rw [tensor_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [q]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [q, Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The coordinate marginal of a product of normalized coordinate laws is that
coordinate's law. Only the normalization of the other coordinates is used; no sign
condition is needed. -/
theorem pushMass_eval_tensor_of_normalized [∀ i, DecidableEq (V i)] (p : (i : I) → V i → ℝ)
    (i : I) (norm : ∀ j, j ≠ i → ∑ b, p j b = 1) :
    pushMass (fun r : (∀ j, V j) => r i) (tensor p) = p i := by
  funext a
  rw [pushMass_eval_tensor_eq_mul_prod,
    Finset.prod_eq_one fun j hj => norm j (Finset.mem_erase.mp hj).1, mul_one]

/-- Total variation of two products is bounded by the sum of the
coordinate total variations. -/
theorem tv_tensor_le (p q : (i : I) → V i → ℝ)
    (pn : ∀ i, IsProbVec (p i)) (qn : ∀ i, IsProbVec (q i)) :
    totalVariation (tensor p) (tensor q) ≤ ∑ i, totalVariation (p i) (q i) := by
  have pm : ∀ i, ∑ a, p i a = 1 := fun i => (pn i).sum_eq_one
  replace pn : ∀ i a, 0 ≤ p i a := fun i => (pn i).nonneg
  have qm : ∀ i, ∑ a, q i a = 1 := fun i => (qn i).sum_eq_one
  replace qn : ∀ i a, 0 ≤ q i a := fun i => (qn i).nonneg
  let after (s : Finset I) (i : I) : V i → ℝ := if i ∈ s then q i else p i
  have travel (s : Finset I) : totalVariation (tensor p) (tensor (after s)) ≤
      ∑ i ∈ s, totalVariation (p i) (q i) := by
    induction s using Finset.induction_on with
    | empty => simp [after, totalVariation]
    | @insert i s hi ih =>
      have step := single_tensor_tv (p := after s) (q := after (insert i s)) i
        (fun j => ⟨fun a => by by_cases hj : j ∈ s <;> simp [after, hj, pn, qn],
          by by_cases hj : j ∈ s <;> simp [after, hj, pm, qm]⟩)
        (fun j ne => by simp [after, Finset.mem_insert, ne])
      have exact : totalVariation (tensor (after s)) (tensor (after (insert i s))) =
          totalVariation (p i) (q i) := by simpa [after, hi] using step
      rw [Finset.sum_insert hi]
      exact (tv_triangle _ _ _).trans (by linarith)
  simpa [after] using travel Finset.univ

/-- The iid law of `n` draws is at total variation at most `n` times the
total variation of one draw. -/
theorem tv_tensor_const_le {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (n : ℕ) :
    totalVariation (tensor fun _ : Fin n => p) (tensor fun _ : Fin n => q) ≤
      n * totalVariation p q := by
  simpa using tv_tensor_le (fun _ : Fin n => p) (fun _ => q) (fun _ => hp) (fun _ => hq)

section CommonFactor

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Attaching a common independent probability law leaves total
variation unchanged. -/
theorem tv_common_factor (p q : Y → ℝ) (r : X → ℝ)
    (rn : IsProbVec r) :
    totalVariation (fun z : Y × X => p z.1 * r z.2) (fun z : Y × X => q z.1 * r z.2) =
      totalVariation p q := by
  obtain ⟨rn, total⟩ := rn
  classical
  have atom (x : Y) (y : X) : |p x * r y - q x * r y| = |p x - q x| * r y := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (rn y)]
  simp only [totalVariation, Fintype.sum_prod_type, atom, ← Finset.mul_sum, total, mul_one]

/-- The product of two probability vectors is a probability vector on the product type. -/
theorem isProbVec_mul_prod {p : X → ℝ} {q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    IsProbVec (fun z : X × Y => p z.1 * q z.2) := by
  refine ⟨fun z => mul_nonneg (hp.nonneg z.1) (hq.nonneg z.2), ?_⟩
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one]

/-- Pushing an independent pair forward along `Prod.map f g` gives the independent pair
of the two images. -/
theorem pushMass_prodMap_mul {A B : Type*} [DecidableEq A] [DecidableEq B] (f : X → A)
    (g : Y → B) (p : X → ℝ) (q : Y → ℝ) (a : A × B) :
    pushMass (Prod.map f g) (fun z : X × Y => p z.1 * q z.2) a =
      pushMass f p a.1 * pushMass g q a.2 := by
  obtain ⟨a, b⟩ := a
  unfold pushMass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

end CommonFactor

section Rectangles

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- A product law gives a rectangle the product of the coordinate masses of
its sides. -/
theorem eventMass_tensor_pi (p : (i : I) → V i → ℝ) (S : (i : I) → Set (V i)) :
    eventMass (tensor p) {r | ∀ i, r i ∈ S i} = ∏ i, eventMass (p i) (S i) := by
  classical
  simp only [eventMass_def]
  calc
    _ = ∑ r, tensor (fun i a => if a ∈ S i then p i a else 0) r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : ∀ i, r i ∈ S i
      · rw [if_pos (show r ∈ {r : ∀ i, V i | ∀ i, r i ∈ S i} from h)]
        exact Finset.prod_congr rfl fun i _ => (if_pos (h i)).symm
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [if_neg (show r ∉ {r : ∀ i, V i | ∀ i, r i ∈ S i} from h)]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    _ = _ := tensor_sum _

/-- Under an iid product, the chance that every coordinate lies in `S` is the
`n`-th power of the mass of `S`. -/
theorem eventMass_tensor_iid_all {A : Type*} [Fintype A] (n : ℕ) (r : A → ℝ) (S : Set A) :
    eventMass (tensor fun _ : Fin n => r) {w | ∀ i, w i ∈ S} = eventMass r S ^ n := by
  rw [eventMass_tensor_pi (fun _ : Fin n => r) (fun _ => S)]
  simp

/-- Under an iid product of a probability vector, the chance that some
coordinate lies in `S` is `1 - (1 - eventMass r S) ^ n`. -/
theorem eventMass_tensor_iid_exists {A : Type*} [Fintype A] {r : A → ℝ} (hr : IsProbVec r)
    (n : ℕ) (S : Set A) :
    eventMass (tensor fun _ : Fin n => r) {w | ∃ i, w i ∈ S} = 1 - (1 - eventMass r S) ^ n := by
  have eq : {w : Fin n → A | ∃ i, w i ∈ S} = {w | ∀ i, w i ∈ Sᶜ}ᶜ := by
    ext w
    simp
  rw [eq, eventMass_compl_eq (isProbVec_tensor fun _ => hr), eventMass_tensor_iid_all,
    eventMass_compl_eq hr]

end Rectangles

/-- The average of a function of some independent coordinates, all with values in `W`. -/
theorem sum_tensor_comp_injective {ι J W : Type*} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    [Fintype W] [DecidableEq W] {p : ι → W → ℝ} (norm : IsRowNormalized p) {e : J → ι}
    (inj : Function.Injective e) (Q : (J → W) → ℝ) :
    ∑ g, tensor p g * Q (fun j => g (e j)) = ∑ g', tensor (fun j => p (e j)) g' * Q g' := by
  have point (g' : J → W) : ∑ g, tensor p g * ∏ j, (if g (e j) = g' j then 1 else 0) =
      tensor (fun j => p (e j)) g' := by
    let f (i : ι) (a : W) : ℝ := Function.extend e (fun j a => if a = g' j then (1 : ℝ) else 0)
      (fun _ _ => 1) i a
    have hf (j : J) (a : W) : f (e j) a = if a = g' j then 1 else 0 := by
      dsimp only [f]
      rw [inj.extend_apply]
    have hf' (i : ι) (hi : i ∉ Set.range e) (a : W) : f i a = 1 := by
      dsimp only [f]
      rw [Function.extend_apply' _ _ _ hi]
    have all (g : ι → W) : ∏ j, (if g (e j) = g' j then 1 else 0) = ∏ i, f i (g i) :=
      Fintype.prod_of_injective e inj _ _ (fun i hi => hf' i hi _) fun j => (hf j _).symm
    simp only [all, tensor, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
      fun i a => p i a * f i a]
    refine (Fintype.prod_of_injective e inj _ _ (fun i hi => ?_) fun j => ?_).symm
    · simpa only [hf' i hi, mul_one] using norm i
    · simp [hf]
  have expand (g : ι → W) : Q (fun j => g (e j)) =
      ∑ g', (∏ j, if g (e j) = g' j then 1 else 0) * Q g' := by
    rw [Finset.sum_eq_single fun j => g (e j)]
    · simp
    · intro g' _ ne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj.symm), zero_mul]
    · simp
  simp only [expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  rw [← point g', Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => by ring

/-- The image of a product law under a map that acts on each coordinate alone is the product of the
images. -/
theorem pushMass_map_tensor {I : Type*} {B W : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (W i)] (f : ∀ i, B i → W i) (p : ∀ i, B i → ℝ) :
    pushMass (fun b i => f i (b i)) (tensor p) = tensor fun i => pushMass (f i) (p i) := by
  funext c
  simp only [tensor, pushMass]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

end

end WeightedMeans.Foundations.Probability
