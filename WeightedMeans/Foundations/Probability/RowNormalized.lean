module

public import WeightedMeans.Foundations.Probability.Vector

@[expose] public section

/-! # Tables whose rows sum to one

A table `K : (b : β) → α b → R`, each row over a finite type, is row-normalized
when every row sums to one: `∀ b, ∑ a, K b a = 1`. Rows may live on different
finite types (`α b`), as for products of laws on different coordinates; the usual
table `K : β → α → R` is the case of a constant `α`. It is the normalization half of
`IsRowStochastic K`, which also asks for nonnegative entries;
`IsRowStochastic.isRowNormalized` and `isRowStochastic_iff_nonneg_and_isRowNormalized`
relate the two.

Many results use only the normalization: total mass, telescoping of a coupling's
marginals, conditional laws whose entries may be signed. They assume
`IsRowNormalized K` and keep their nonnegativity, if any, elsewhere (often inside a
coupling family). The predicate unfolds to the inline spelling, so either form is
accepted where the other is expected. A table in a type with no sign
(`ℝ≥0`, `ℕ`) is covered by the same name. -/

namespace WeightedMeans.Foundations.Probability

open Finset

variable {β R : Type*} {α : β → Type*} [∀ b, Fintype (α b)] [AddCommMonoid R] [One R]

/-- Every row `K b` of the table `K : (b : β) → α b → R` sums to one. -/
def IsRowNormalized (K : (b : β) → α b → R) : Prop := ∀ b, ∑ a, K b a = 1

theorem isRowNormalized_iff {K : (b : β) → α b → R} :
    IsRowNormalized K ↔ ∀ b, ∑ a, K b a = 1 :=
  Iff.rfl

/-- The row-sum projection. -/
theorem IsRowNormalized.sum_eq_one {K : (b : β) → α b → R} (h : IsRowNormalized K) (b : β) :
    ∑ a, K b a = 1 :=
  h b

/-- Restricting to a family of rows keeps the normalization. -/
theorem IsRowNormalized.comp {γ : Type*} {K : (b : β) → α b → R} (h : IsRowNormalized K)
    (g : γ → β) : IsRowNormalized (fun c => K (g c)) :=
  fun c => h (g c)

section Constant

variable {α : Type*} [Fintype α]

/-- Reindexing the columns by an equivalence keeps the normalization. -/
theorem IsRowNormalized.comp_equiv {γ : Type*} [Fintype γ] {K : β → α → R}
    (h : IsRowNormalized K) (e : γ ≃ α) : IsRowNormalized (fun b c => K b (e c)) :=
  fun b => (Equiv.sum_comp e (K b)).trans (h b)

variable {K : β → α → ℝ}

/-- A row-stochastic table is row-normalized. -/
theorem IsRowStochastic.isRowNormalized (h : IsRowStochastic K) : IsRowNormalized K :=
  h.sum_eq_one

/-- Row-stochastic is nonnegativity together with row normalization. -/
theorem isRowStochastic_iff_nonneg_and_isRowNormalized :
    IsRowStochastic K ↔ (∀ b a, 0 ≤ K b a) ∧ IsRowNormalized K :=
  ⟨fun h => ⟨h.nonneg, h.isRowNormalized⟩, fun h => IsRowStochastic.mk h.1 h.2⟩

/-- A row-normalized table with nonnegative entries is row-stochastic. -/
theorem IsRowNormalized.isRowStochastic (h : IsRowNormalized K) (nonneg : ∀ b a, 0 ≤ K b a) :
    IsRowStochastic K :=
  IsRowStochastic.mk nonneg h

end Constant

/-- Every row of a row-normalized real table with nonnegative entries is a probability
vector. -/
theorem IsRowNormalized.isProbVec {K : (b : β) → α b → ℝ} (h : IsRowNormalized K)
    (nonneg : ∀ b a, 0 ≤ K b a) (b : β) : IsProbVec (K b) :=
  ⟨nonneg b, h b⟩

end WeightedMeans.Foundations.Probability
