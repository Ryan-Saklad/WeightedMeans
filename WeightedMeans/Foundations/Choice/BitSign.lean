module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-! # Signs of bits

A bit is read as a sign in any ring `R`:

* `boolSign b` sends `true ↦ 1` and `false ↦ -1`;
* `zmodTwoSign x` sends `0 ↦ 1` and `1 ↦ -1` on `ZMod 2`.

The `ZMod 2` sign turns addition into multiplication, so the sign of a parity is the
product of the signs (`zmodTwoSign_add`, `zmodTwoSign_sum`). On `Bool` the sign of
`a == b` is the product of the signs (`boolSign_beq`), and the sign of `xor a b` is
its negative (`boolSign_xor`). Negating a bit negates its sign (`boolSign_not`), and
every sign squares to one. The opposite orientation `true ↦ -1` is `boolSign (!b)`.
-/

@[expose] public section

namespace WeightedMeans.Foundations.Choice

open Finset

section Bool

variable {R : Type*} [Ring R]

/-- The sign of a bit: `true ↦ 1`, `false ↦ -1`. -/
def boolSign (b : Bool) : R := if b then 1 else -1

@[simp] theorem boolSign_true : (boolSign true : R) = 1 := rfl

@[simp] theorem boolSign_false : (boolSign false : R) = -1 := rfl

/-- Flipping a bit negates its sign. -/
theorem boolSign_not (b : Bool) : (boolSign (!b) : R) = -boolSign b := by
  cases b <;> simp

/-- Every bit sign squares to one. -/
@[simp] theorem boolSign_mul_self (b : Bool) : (boolSign b : R) * boolSign b = 1 := by
  cases b <;> simp

theorem boolSign_sq (b : Bool) : (boolSign b : R) ^ 2 = 1 := by
  rw [sq, boolSign_mul_self]

/-- The sign of the agreement bit `a == b` is the product of the signs. -/
theorem boolSign_beq (a b : Bool) : (boolSign (a == b) : R) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp

/-- The sign of `xor a b` is minus the product of the signs. -/
theorem boolSign_xor (a b : Bool) : (boolSign (xor a b) : R) = -(boolSign a * boolSign b) := by
  cases a <;> cases b <;> simp

/-- Bit signs commute with ring maps; in particular the integer sign casts to the sign. -/
theorem map_boolSign {S : Type*} [Ring S] (f : R →+* S) (b : Bool) :
    f (boolSign b) = boolSign b := by
  cases b <;> simp

theorem abs_boolSign (b : Bool) : |(boolSign b : ℝ)| = 1 := by
  cases b <;> simp

end Bool

section ZModTwo

variable {R : Type*} [Ring R]

/-- The sign of an element of `ZMod 2`: `0 ↦ 1`, `1 ↦ -1`. -/
def zmodTwoSign (x : ZMod 2) : R := if x = 0 then 1 else -1

private theorem zmodTwo_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  let v : Fin 2 := x
  have h : v = 0 ∨ v = 1 := by omega
  exact h

@[simp] theorem zmodTwoSign_zero : (zmodTwoSign 0 : R) = 1 := by
  simp [zmodTwoSign]

@[simp] theorem zmodTwoSign_one : (zmodTwoSign 1 : R) = -1 := by
  simp [zmodTwoSign]

/-- The sign of a sum in `ZMod 2` is the product of the signs. -/
theorem zmodTwoSign_add (x y : ZMod 2) :
    (zmodTwoSign (x + y) : R) = zmodTwoSign x * zmodTwoSign y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmodTwo_cases x with rfl | rfl <;> rcases zmodTwo_cases y with rfl | rfl <;>
    simp [h11]

/-- The sign of a parity is the product of the signs of its terms. -/
theorem zmodTwoSign_sum {S ι : Type*} [CommRing S] (s : Finset ι) (v : ι → ZMod 2) :
    (zmodTwoSign (∑ i ∈ s, v i) : S) = ∏ i ∈ s, zmodTwoSign (v i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zmodTwoSign_add, ih]

/-- Every `ZMod 2` sign is `1` or `-1`. -/
theorem zmodTwoSign_eq_one_or (x : ZMod 2) :
    (zmodTwoSign x : R) = 1 ∨ (zmodTwoSign x : R) = -1 := by
  rcases zmodTwo_cases x with rfl | rfl <;> simp

end ZModTwo

end WeightedMeans.Foundations.Choice
