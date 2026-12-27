module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Tactic

/-! # Probability vectors, row-stochastic tables and full support

A probability vector on a finite type has nonnegative entries summing to one.
Its coefficient type can be any additive commutative monoid with an order relation
and a distinguished one. The real specializations support the analytic API.

* `IsProbVec p`: `(∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1`. It is the predicate form of
  Mathlib's standard simplex: `isProbVec_iff_exists_stdSimplex` identifies it with
  the weights of a `Convexity.StdSimplex R α`.
* `IsRowStochastic K`: every row `K b` of a table `K : β → α → ℝ` is a
  probability vector. For square tables this is `Matrix.rowStochastic`.
* `IsFullSupport p`: every entry of `p` is strictly positive.

The predicate is a conjunction rather than a structure so that `⟨nonneg, sum⟩`,
`h.1` and `h.2` keep working; `IsProbVec.mk`, `IsProbVec.nonneg` and
`IsProbVec.sum_eq_one` are the named forms.

`isProbVec_ratCast_iff` and `isProbVec_nnrealCast_iff` read rational and
nonnegative-real vectors through their real cast.
-/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open Finset

variable {α β : Type*}

section ProbVec

variable [Fintype α]

section Coefficients

variable {R : Type*} [AddCommMonoid R] [One R] [LE R]

/-- `p` is a probability vector: its entries are nonnegative and sum to one.
This is membership in the standard simplex of `α → R`. -/
def IsProbVec (p : α → R) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

theorem isProbVec_iff {p : α → R} : IsProbVec p ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 := Iff.rfl

namespace IsProbVec

variable {p : α → R}

theorem mk (nonneg : ∀ a, 0 ≤ p a) (sum_eq_one : ∑ a, p a = 1) : IsProbVec p :=
  ⟨nonneg, sum_eq_one⟩

theorem nonneg (h : IsProbVec p) (a : α) : 0 ≤ p a := h.1 a

theorem sum_eq_one (h : IsProbVec p) : ∑ a, p a = 1 := h.2

/-- Relabelling the entries along a bijection keeps a probability vector. -/
theorem comp_equiv [Fintype β] (h : IsProbVec p) (e : β ≃ α) : IsProbVec (p ∘ e) :=
  ⟨fun b => h.nonneg (e b), by rw [← h.sum_eq_one]; exact Fintype.sum_equiv e _ _ fun _ => rfl⟩

end IsProbVec

end Coefficients

namespace IsProbVec

variable {p q : α → ℝ}

/-- Each entry of a probability vector is at most one. -/
theorem le_one (h : IsProbVec p) (a : α) : p a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => h.nonneg b) (Finset.mem_univ a)

/-- The mass of any finite set of entries is at most one. -/
theorem sum_le_one (h : IsProbVec p) (s : Finset α) : ∑ a ∈ s, p a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ => h.nonneg a

theorem exists_pos (h : IsProbVec p) : ∃ a, 0 < p a := by
  by_contra! hle
  have : ∑ a, p a ≤ 0 := Finset.sum_nonpos fun a _ => hle a
  linarith [h.sum_eq_one]

theorem nonempty (h : IsProbVec p) : Nonempty α :=
  let ⟨a, _⟩ := h.exists_pos; ⟨a⟩

/-- Probability vectors are closed under convex combinations. -/
theorem mix (hp : IsProbVec p) (hq : IsProbVec q) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    IsProbVec (fun a => t * p a + (1 - t) * q a) :=
  ⟨fun a => add_nonneg (mul_nonneg t0 (hp.nonneg a)) (mul_nonneg (by linarith) (hq.nonneg a)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one,
      hq.sum_eq_one]; ring⟩

end IsProbVec

/-- The point mass at `a`. -/
theorem isProbVec_dirac [DecidableEq α] (a : α) :
    IsProbVec (fun b => if b = a then (1 : ℝ) else 0) :=
  ⟨fun b => by dsimp only; split <;> norm_num, by simp⟩

/-- The uniform vector on a nonempty finite type. -/
theorem isProbVec_uniform [Nonempty α] : IsProbVec (fun _ : α => 1 / (Fintype.card α : ℝ)) :=
  ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp⟩

/-! ### The standard simplex -/

section StdSimplex

variable {R : Type*} [AddCommMonoid R] [One R] [LE R]

/-- The weights of a point of Mathlib's standard simplex form a probability vector. -/
theorem isProbVec_weights (w : Convexity.StdSimplex R α) : IsProbVec ⇑w.weights :=
  ⟨w.nonneg, by simpa [Finsupp.sum_fintype] using w.total⟩

/-- A probability vector as a point of Mathlib's standard simplex. -/
noncomputable def IsProbVec.toStdSimplex {p : α → R} (h : IsProbVec p) : Convexity.StdSimplex R α where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg a := by simpa using h.nonneg a
  total := by simpa [Finsupp.sum_fintype] using h.sum_eq_one

@[simp] theorem IsProbVec.toStdSimplex_weights {p : α → R} (h : IsProbVec p) :
    ⇑h.toStdSimplex.weights = p := by
  simp [IsProbVec.toStdSimplex]

/-- Probability vectors are exactly the weight functions of the standard simplex. -/
theorem isProbVec_iff_exists_stdSimplex {p : α → R} :
    IsProbVec p ↔ ∃ w : Convexity.StdSimplex R α, ⇑w.weights = p :=
  ⟨fun h => ⟨h.toStdSimplex, h.toStdSimplex_weights⟩, fun ⟨w, hw⟩ => hw ▸ isProbVec_weights w⟩

end StdSimplex

/-! ### Change of coefficients -/

/-- An order-preserving and order-reflecting additive homomorphism that preserves one
preserves and reflects the probability-vector predicate. -/
theorem IsProbVec.map_iff {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S] [One R] [One S]
    [PartialOrder R] [PartialOrder S] [FunLike F R S] [AddMonoidHomClass F R S] [OneHomClass F R S]
    (f : F) (order : ∀ a b, f a ≤ f b ↔ a ≤ b) (p : α → R) :
    IsProbVec (fun a => f (p a)) ↔ IsProbVec p := by
  have injective : Function.Injective f := fun a b eq =>
    le_antisymm ((order a b).mp (le_of_eq eq)) ((order b a).mp (le_of_eq eq.symm))
  unfold IsProbVec
  refine and_congr (forall_congr' fun a => ?_) ?_
  · rw [← map_zero f, order]
  · rw [← map_sum, ← map_one f, injective.eq_iff]

/-- A rational vector has nonnegative entries summing to one exactly when its real cast is a
probability vector. -/
theorem isProbVec_ratCast_iff {p : α → ℚ} :
    IsProbVec (fun a => (p a : ℝ)) ↔ (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 :=
  IsProbVec.map_iff (Rat.castHom ℝ) (fun _ _ => Rat.cast_le) p

/-- A vector of nonnegative reals is a probability vector, read through its real cast,
exactly when it sums to one. -/
theorem isProbVec_nnrealCast_iff {w : α → NNReal} :
    IsProbVec (fun a => (w a : ℝ)) ↔ ∑ a, w a = 1 :=
  (IsProbVec.map_iff NNReal.toRealHom (fun _ _ => NNReal.coe_le_coe) w).trans
    ⟨IsProbVec.sum_eq_one, fun h => ⟨fun _ => zero_le, h⟩⟩

end ProbVec

/-! ### Row-stochastic tables -/

section RowStochastic

variable [Fintype α]

/-- Every row `K b` of the table `K : β → α → ℝ` is a probability vector:
a Markov kernel from `β` to the finite type `α`, written as a real table. -/
def IsRowStochastic (K : β → α → ℝ) : Prop := ∀ b, IsProbVec (K b)

namespace IsRowStochastic

variable {K : β → α → ℝ}

theorem mk (nonneg : ∀ b a, 0 ≤ K b a) (sum_eq_one : ∀ b, ∑ a, K b a = 1) : IsRowStochastic K :=
  fun b => ⟨nonneg b, sum_eq_one b⟩

theorem row (h : IsRowStochastic K) (b : β) : IsProbVec (K b) := h b

theorem nonneg (h : IsRowStochastic K) (b : β) (a : α) : 0 ≤ K b a := (h b).nonneg a

theorem sum_eq_one (h : IsRowStochastic K) (b : β) : ∑ a, K b a = 1 := (h b).sum_eq_one

/-- Averaging the rows against a probability vector gives a probability vector. -/
theorem mix [Fintype β] (h : IsRowStochastic K) {q : β → ℝ} (hq : IsProbVec q) :
    IsProbVec (fun a => ∑ b, q b * K b a) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => mul_nonneg (hq.nonneg b) (h.nonneg b a), ?_⟩
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h.sum_eq_one, hq.sum_eq_one]

end IsRowStochastic

theorem isRowStochastic_iff {K : β → α → ℝ} :
    IsRowStochastic K ↔ (∀ b a, 0 ≤ K b a) ∧ ∀ b, ∑ a, K b a = 1 :=
  ⟨fun h => ⟨h.nonneg, h.sum_eq_one⟩, fun h => .mk h.1 h.2⟩

/-- For square tables, row-stochastic in this sense is Mathlib's `Matrix.rowStochastic`. -/
theorem isRowStochastic_iff_mem_rowStochastic [DecidableEq α] (M : Matrix α α ℝ) :
    IsRowStochastic (fun i j => M i j) ↔ M ∈ Matrix.rowStochastic ℝ α := by
  rw [Matrix.mem_rowStochastic_iff_sum, isRowStochastic_iff]

end RowStochastic

/-! ### Full support -/

/-- Every entry of `p` is strictly positive. For a probability vector this says
that every point of the finite type has positive probability. -/
def IsFullSupport (p : α → ℝ) : Prop := ∀ a, 0 < p a

theorem IsFullSupport.pos {p : α → ℝ} (h : IsFullSupport p) (a : α) : 0 < p a := h a

theorem IsFullSupport.ne_zero {p : α → ℝ} (h : IsFullSupport p) (a : α) : p a ≠ 0 := (h a).ne'

theorem IsFullSupport.nonneg {p : α → ℝ} (h : IsFullSupport p) (a : α) : 0 ≤ p a := (h a).le

/-- For nonnegative entries, full support means no entry vanishes. -/
theorem isFullSupport_iff_ne_zero {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) :
    IsFullSupport p ↔ ∀ a, p a ≠ 0 :=
  ⟨fun h a => h.ne_zero a, fun h a => lt_of_le_of_ne (hp a) (h a).symm⟩

end WeightedMeans.Foundations.Probability
