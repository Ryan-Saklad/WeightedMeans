module

public import Mathlib.Tactic
public import WeightedMeans.Foundations.Probability.Vector

/-! # Finite couplings, total variation and pushforward of masses

The shared base for coupling arguments on finite types. Laws are real vectors
`X → ℝ`; nothing here requires them to sum to one, so the same statements apply
inside a block of mass smaller than one.

* `IsCoupling p q J`: `J` is a nonnegative table on `X × Y` whose row sums are
  `p` and whose column sums are `q`.
* `totalVariation p q`: half the ℓ¹ distance `(∑ y, |p y - q y|) / 2`.
* `disagreement J`: the mass of `J` off the diagonal.
* `pushMass f p`: the image of the masses `p` under a map `f`,
  `pushMass f p a = ∑ x with f x = a, p x`.
* `eventMass p s`: the mass `∑ x ∈ s, p x` of an event.

Bridges to `PMF` and `Measure` are in `WeightedMeans.Foundations.Probability.Bridges`.
-/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open Finset

section Coupling

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A coupling of finite masses `p` on `X` and `q` on `Y`: a nonnegative table
`J` on `X × Y` with row sums `p` and column sums `q`. The masses need not be
normalised, so `p` and `q` only have to have the same total. -/
structure IsCoupling (p : X → ℝ) (q : Y → ℝ) (J : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ J x y
  row : ∀ x, ∑ y, J x y = p x
  col : ∀ y, ∑ x, J x y = q y

namespace IsCoupling

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Swapping the two coordinates of a coupling of `p` and `q` gives a coupling of `q` and `p`. -/
theorem transpose (hJ : IsCoupling p q J) : IsCoupling q p (fun y x => J x y) :=
  ⟨fun y x => hJ.nonneg x y, hJ.col, hJ.row⟩

/-- The two marginals of a coupling have the same total mass. -/
theorem sum_eq (hJ : IsCoupling p q J) : ∑ x, p x = ∑ y, q y := by
  simp only [← hJ.row, ← hJ.col]
  exact Finset.sum_comm

/-- The total mass of a coupling is the total mass of its first marginal. -/
theorem total (hJ : IsCoupling p q J) : ∑ x, ∑ y, J x y = ∑ x, p x := by
  simp only [hJ.row]

theorem left_nonneg (hJ : IsCoupling p q J) (x : X) : 0 ≤ p x := by
  rw [← hJ.row x]; exact Finset.sum_nonneg fun y _ => hJ.nonneg x y

theorem right_nonneg (hJ : IsCoupling p q J) (y : Y) : 0 ≤ q y := by
  rw [← hJ.col y]; exact Finset.sum_nonneg fun x _ => hJ.nonneg x y

/-- Every cell is at most the mass of its row. -/
theorem le_left (hJ : IsCoupling p q J) (x : X) (y : Y) : J x y ≤ p x := by
  rw [← hJ.row x]
  exact Finset.single_le_sum (fun j _ => hJ.nonneg x j) (Finset.mem_univ y)

/-- Every cell is at most the mass of its column. -/
theorem le_right (hJ : IsCoupling p q J) (x : X) (y : Y) : J x y ≤ q y := by
  rw [← hJ.col y]
  exact Finset.single_le_sum (fun i _ => hJ.nonneg i y) (Finset.mem_univ x)

end IsCoupling

/-- The independent coupling of two nonnegative masses with total one. -/
theorem isCoupling_mul {p : X → ℝ} {q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    IsCoupling p q (fun x y => p x * q y) := by
  obtain ⟨hp, hp1⟩ := hp
  obtain ⟨hq, hq1⟩ := hq
  exact ⟨fun x y => mul_nonneg (hp x) (hq y), fun x => by rw [← Finset.mul_sum, hq1, mul_one],
    fun y => by rw [← Finset.sum_mul, hp1, one_mul]⟩

end Coupling

section TotalVariation

variable {Y : Type*} [Fintype Y]

/-- Total variation between finite masses: half the ℓ¹ distance,
`(∑ y, |p y - q y|) / 2`. -/
noncomputable def totalVariation (p q : Y → ℝ) : ℝ := (∑ y, |p y - q y|) / 2

theorem totalVariation_comm (p q : Y → ℝ) : totalVariation p q = totalVariation q p := by
  simp only [totalVariation, abs_sub_comm]

theorem totalVariation_nonneg (p q : Y → ℝ) : 0 ≤ totalVariation p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

@[simp] theorem totalVariation_self (p : Y → ℝ) : totalVariation p p = 0 := by
  simp [totalVariation]

/-- The triangle inequality for total variation. -/
theorem tv_triangle (p q r : Y → ℝ) :
    totalVariation p r ≤ totalVariation p q + totalVariation q r := by
  simp only [totalVariation, ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => abs_sub_le _ _ _) (by norm_num)

/-- When the two masses have the same total, total variation is that total
minus the common mass `∑ min (p i) (q i)`. -/
theorem totalVariation_eq {p q : Y → ℝ} (mass : ∑ i, p i = ∑ i, q i) :
    totalVariation p q = (∑ i, p i) - ∑ i, min (p i) (q i) := by
  have eq (i : Y) : |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    by_cases h : p i ≤ q i
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp only [totalVariation, eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← mass]
  ring

variable [DecidableEq Y]

/-- Total mass off the diagonal of a joint table. -/
def disagreement (J : Y → Y → ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else J i j

/-- The off-diagonal mass of a coupling is the total mass minus the diagonal. -/
theorem disagreement_eq {p q : Y → ℝ} {J : Y → Y → ℝ} (hJ : IsCoupling p q J) :
    disagreement J = (∑ i, p i) - ∑ i, J i i := by
  rw [disagreement, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have split (j : Y) : (if i = j then 0 else J i j) = J i j - (if i = j then J i j else 0) := by
    by_cases h : i = j <;> simp [h]
  simp [split, Finset.sum_sub_distrib, hJ.row]

end TotalVariation

section Push

variable {X A B : Type*} [Fintype X]

/-- The image of finite masses `p` on `X` under `f : X → A`:
`pushMass f p a = ∑ x with f x = a, p x`. -/
def pushMass [DecidableEq A] (f : X → A) (p : X → ℝ) (a : A) : ℝ :=
  ∑ i, if f i = a then p i else 0

theorem pushMass_sum [Fintype A] [DecidableEq A] (f : X → A) (p : X → ℝ) :
    ∑ a, pushMass f p a = ∑ i, p i := by
  unfold pushMass
  rw [Finset.sum_comm]; simp

theorem pushMass_nonneg [DecidableEq A] (f : X → A) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (a : A) :
    0 ≤ pushMass f p a :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hp]

/-- The finite change-of-variables identity for a map. -/
theorem pushMass_integral [Fintype A] [DecidableEq A] (f : X → A) (p : X → ℝ) (w : A → ℝ) :
    ∑ a, pushMass f p a * w a = ∑ x, p x * w (f x) := by
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem pushMass_id [DecidableEq X] (q : X → ℝ) : pushMass id q = q := by
  funext y
  simp [pushMass]

/-- Pushing forward along `f` and then `g` is pushing forward along `g ∘ f`. -/
theorem pushMass_comp [Fintype A] [DecidableEq A] [DecidableEq B] (f : X → A) (g : A → B)
    (p : X → ℝ) : pushMass g (pushMass f p) = pushMass (g ∘ f) p := by
  funext b
  have h := pushMass_integral f p (fun a => if g a = b then (1 : ℝ) else 0)
  simpa [pushMass, mul_ite] using h

end Push

section Event

variable {X : Type*} [Fintype X]

/-- The mass `∑ x ∈ s, p x` of an event `s` under finite masses `p`. -/
noncomputable def eventMass (p : X → ℝ) (s : Set X) : ℝ := by
  classical exact ∑ x, if x ∈ s then p x else 0

/-- `eventMass` with any decidability instance for membership. -/
theorem eventMass_def (p : X → ℝ) (s : Set X) [DecidablePred (· ∈ s)] :
    eventMass p s = ∑ x, if x ∈ s then p x else 0 := by
  unfold eventMass
  congr 1; funext x; congr 1

theorem eventMass_eq_sum_filter (p : X → ℝ) (s : Set X) [DecidablePred (· ∈ s)] :
    eventMass p s = ∑ x ∈ Finset.univ.filter (· ∈ s), p x := by
  rw [eventMass_def, Finset.sum_filter]

/-- An event mass is the push of the masses through the indicator of the event. -/
theorem eventMass_eq_pushMass (p : X → ℝ) (s : Set X) [DecidablePred (· ∈ s)] :
    eventMass p s = pushMass (fun x => decide (x ∈ s)) p true := by
  rw [eventMass_def, pushMass]
  simp

theorem eventMass_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Set X) : 0 ≤ eventMass p s := by
  classical
  rw [eventMass_def]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp]

@[simp] theorem eventMass_univ (p : X → ℝ) : eventMass p Set.univ = ∑ x, p x := by
  classical
  simp [eventMass_def]

@[simp] theorem eventMass_empty (p : X → ℝ) : eventMass p ∅ = 0 := by
  classical
  simp [eventMass_def]

theorem eventMass_mono {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {s t : Set X} (st : s ⊆ t) :
    eventMass p s ≤ eventMass p t := by
  classical
  rw [eventMass_def, eventMass_def]
  exact Finset.sum_le_sum fun x _ => by
    by_cases hs : x ∈ s
    · simp [hs, st hs]
    · by_cases ht : x ∈ t <;> simp [hs, ht, hp]

/-- The mass of an event plus the mass of its complement is the total mass. -/
theorem eventMass_add_compl (p : X → ℝ) (s : Set X) :
    eventMass p s + eventMass p sᶜ = ∑ x, p x := by
  classical
  rw [eventMass_def, eventMass_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ s <;> simp [h]

/-- Under nonnegative masses an event carries at most the total mass. -/
theorem eventMass_le_sum {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Set X) :
    eventMass p s ≤ ∑ x, p x :=
  (eventMass_mono hp (Set.subset_univ s)).trans_eq (eventMass_univ p)

/-- Under a probability vector an event has mass at most one. -/
theorem eventMass_le_one {p : X → ℝ} (hp : IsProbVec p) (s : Set X) : eventMass p s ≤ 1 :=
  (eventMass_le_sum hp.nonneg s).trans_eq hp.sum_eq_one

/-- Under a probability vector the complement of an event has the remaining mass. -/
theorem eventMass_compl_eq {p : X → ℝ} (hp : IsProbVec p) (s : Set X) :
    eventMass p sᶜ = 1 - eventMass p s := by
  have h := eventMass_add_compl p s
  rw [hp.sum_eq_one] at h
  linarith

end Event

end WeightedMeans.Foundations.Probability
