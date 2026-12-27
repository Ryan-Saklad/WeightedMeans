module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! # Worst-case risk and minimax value

A decision problem has strategies `a : A` (estimators, samplers, randomised
reports) and states `θ : Θ` (laws, worlds, pairs of inputs), with a real risk
`risk a θ`. Only the states in an admissible set `states : Set Θ` count.

* `worstRisk r states = sup {r θ | θ ∈ states}`: the worst case of one strategy.
* `minimaxValue risk states = inf_a worstRisk (risk a) states`: the best
  worst case.
* `maximinValue risk states = sup {inf_a risk a θ | θ ∈ states}`: the hardest
  state against the best response.

These are real `sSup`/`sInf`, so the lemmas carry the boundedness and
nonemptiness hypotheses that make them meaningful. The main facts are weak
duality `maximinValue_le_minimaxValue` and monotonicity in the admissible set
`minimaxValue_mono`. -/

namespace WeightedMeans.Foundations.Decision

variable {A Θ : Type*}

/-- The worst-case risk of one strategy over the admissible states. -/
noncomputable def worstRisk (r : Θ → ℝ) (states : Set Θ) : ℝ := sSup (r '' states)

/-- The minimax value: the infimum over strategies of the worst-case risk. -/
noncomputable def minimaxValue (risk : A → Θ → ℝ) (states : Set Θ) : ℝ :=
  ⨅ a, worstRisk (risk a) states

/-- The maximin value: the supremum over admissible states of the best risk
any strategy achieves there. -/
noncomputable def maximinValue (risk : A → Θ → ℝ) (states : Set Θ) : ℝ :=
  sSup ((fun θ => ⨅ a, risk a θ) '' states)

section WorstRisk

variable {r : Θ → ℝ} {states : Set Θ}

theorem worstRisk_def (r : Θ → ℝ) (states : Set Θ) : worstRisk r states = sSup (r '' states) :=
  rfl

/-- An admissible state's risk is at most the worst case. -/
theorem le_worstRisk (bdd : BddAbove (r '' states)) {θ : Θ} (hθ : θ ∈ states) :
    r θ ≤ worstRisk r states :=
  le_csSup bdd ⟨θ, hθ, rfl⟩

/-- A bound on every admissible state bounds the worst case. -/
theorem worstRisk_le (ne : states.Nonempty) {c : ℝ} (h : ∀ θ ∈ states, r θ ≤ c) :
    worstRisk r states ≤ c :=
  csSup_le (ne.image r) (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)

theorem worstRisk_le_iff (ne : states.Nonempty) (bdd : BddAbove (r '' states)) {c : ℝ} :
    worstRisk r states ≤ c ↔ ∀ θ ∈ states, r θ ≤ c :=
  ⟨fun h _ hθ => (le_worstRisk bdd hθ).trans h, worstRisk_le ne⟩

/-- Enlarging the admissible set can only raise the worst case. -/
theorem worstRisk_mono {states' : Set Θ} (sub : states ⊆ states') (ne : states.Nonempty)
    (bdd : BddAbove (r '' states')) : worstRisk r states ≤ worstRisk r states' :=
  csSup_le_csSup bdd (ne.image r) (Set.image_mono sub)

/-- A pointwise smaller risk has a smaller worst case. -/
theorem worstRisk_le_worstRisk {r' : Θ → ℝ} (ne : states.Nonempty)
    (bdd : BddAbove (r' '' states)) (h : ∀ θ ∈ states, r θ ≤ r' θ) :
    worstRisk r states ≤ worstRisk r' states :=
  worstRisk_le ne fun θ hθ => (h θ hθ).trans (le_worstRisk bdd hθ)

/-- The worst case over a nonempty finite set is the finite maximum. -/
theorem worstRisk_finset (s : Finset Θ) (hs : s.Nonempty) (r : Θ → ℝ) :
    worstRisk r ↑s = s.sup' hs r :=
  (Finset.sup'_eq_csSup_image s hs r).symm

end WorstRisk

section Minimax

variable {risk : A → Θ → ℝ} {states : Set Θ}

theorem minimaxValue_def (risk : A → Θ → ℝ) (states : Set Θ) :
    minimaxValue risk states = sInf (Set.range fun a => worstRisk (risk a) states) :=
  rfl

/-- The minimax value is at most the worst case of any strategy. -/
theorem minimaxValue_le (bdd : BddBelow (Set.range fun a => worstRisk (risk a) states)) (a : A) :
    minimaxValue risk states ≤ worstRisk (risk a) states :=
  ciInf_le bdd a

/-- A lower bound on every strategy's worst case bounds the minimax value. -/
theorem le_minimaxValue [Nonempty A] {c : ℝ} (h : ∀ a, c ≤ worstRisk (risk a) states) :
    c ≤ minimaxValue risk states :=
  le_ciInf h

/-- To bound the minimax value from below it suffices that every strategy has
an admissible state of risk at least `c`. -/
theorem le_minimaxValue_of_forall_exists [Nonempty A] {c : ℝ}
    (bdd : ∀ a, BddAbove (risk a '' states)) (h : ∀ a, ∃ θ ∈ states, c ≤ risk a θ) :
    c ≤ minimaxValue risk states :=
  le_minimaxValue fun a => by
    obtain ⟨θ, hθ, hc⟩ := h a
    exact hc.trans (le_worstRisk (bdd a) hθ)

/-- Monotonicity in the admissible set: more admissible states make the game
harder for the strategist. -/
theorem minimaxValue_mono [Nonempty A] {states' : Set Θ} (sub : states ⊆ states')
    (ne : states.Nonempty) (bdd : ∀ a, BddAbove (risk a '' states'))
    (below : BddBelow (Set.range fun a => worstRisk (risk a) states)) :
    minimaxValue risk states ≤ minimaxValue risk states' :=
  ciInf_mono below fun a => worstRisk_mono sub ne (bdd a)

/-- Weak duality: the maximin value is at most the minimax value. The
hypotheses ask that each strategy's risk be bounded above on the admissible
states and each admissible state's risk be bounded below over strategies. -/
theorem maximinValue_le_minimaxValue [Nonempty A] (ne : states.Nonempty)
    (above : ∀ a, BddAbove (risk a '' states))
    (below : ∀ θ ∈ states, BddBelow (Set.range fun a => risk a θ)) :
    maximinValue risk states ≤ minimaxValue risk states := by
  apply csSup_le (ne.image _)
  rintro _ ⟨θ, hθ, rfl⟩
  exact le_ciInf fun a => (ciInf_le (below θ hθ) a).trans (le_worstRisk (above a) hθ)

end Minimax

end WeightedMeans.Foundations.Decision
