module

public import WeightedMeans.Foundations.Probability.UniformLaws
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! # Uniform labels drawn with replacement

For finitely many positions, the chance of reusing a label vanishes as
the label set grows. A lower bound tested on injective assignments alone
therefore yields a bound on the expectation for all assignments.
-/

namespace WeightedMeans.Foundations.Probability

open WeightedMeans.Foundations.Decision MeasureTheory Finset
open scoped Classical

variable {S T : Type*} [Fintype S] [DecidableEq S] [Fintype T]

/-- Overwriting one of two equal labels saves space for one more tag. -/
theorem card_equal_tags_mul_le (i j : S) (hij : i ≠ j) [DecidableEq T] :
    (univ.filter (fun a : S → T => a i = a j)).card * Fintype.card T ≤
      Fintype.card (S → T) := by
  let B := univ.filter (fun a : S → T => a i = a j)
  let encode (u : B × T) : S → T := Function.update u.1.1 i u.2
  have inj : Function.Injective encode := by
    rintro ⟨⟨a, ha⟩, t⟩ ⟨⟨b, hb⟩, u⟩ h
    have eq (l : S) (hl : l ≠ i) : a l = b l := by
      simpa [encode, hl] using congrFun h l
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext l
      by_cases hl : l = i
      · subst l
        exact (mem_filter.mp ha).2.trans ((eq j hij.symm).trans (mem_filter.mp hb).2.symm)
      · exact eq l hl
    · simpa [encode] using congrFun h i
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective encode inj

/-- A union bound over ordered pairs of positions. -/
theorem card_repeated_tags_mul_le [DecidableEq T] :
    (univ.filter (fun a : S → T => ¬ Function.Injective a)).card * Fintype.card T ≤
      Fintype.card S ^ 2 * Fintype.card (S → T) := by
  classical
  let pair (p : S × S) := univ.filter (fun a : S → T => p.1 ≠ p.2 ∧ a p.1 = a p.2)
  have cover : (univ.filter (fun a : S → T => ¬ Function.Injective a)) ⊆ univ.biUnion pair := by
    intro a ha
    have h := (mem_filter.mp ha).2
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, eq, ne⟩ := h
    exact mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨mem_univ _, ne, eq⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card cover).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum (g := fun _ => Fintype.card (S → T)) (fun p _ => ?_)).trans ?_
  · by_cases h : p.1 = p.2
    · simp [pair, h]
    · simpa [pair, h] using card_equal_tags_mul_le (T := T) p.1 p.2 h
  · simp [Fintype.card_prod, sq]

variable [Nonempty T]

/-- If a nonnegative payoff is at least `B` whenever all labels are distinct,
its expectation is at least `B` times one minus the ordered-pair bound. -/
theorem expectation_uniformVec_ge_of_injective (f : (S → T) → ℝ) (hf : ∀ a, 0 ≤ f a)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, Function.Injective a → B ≤ f a) :
    (1 - (Fintype.card S : ℝ) ^ 2 / Fintype.card T) * B ≤
      expectation (uniformVec (S → T)) f := by
  classical
  let bad := univ.filter (fun a : S → T => ¬ Function.Injective a)
  have hsize : (bad.card : ℝ) * Fintype.card T ≤
      (Fintype.card S : ℝ) ^ 2 * Fintype.card (S → T) := by
    exact_mod_cast card_repeated_tags_mul_le (S := S) (T := T)
  have hpos : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos' : 0 < (Fintype.card (S → T) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsize' : (bad.card : ℝ) / Fintype.card (S → T) ≤
      (Fintype.card S : ℝ) ^ 2 / Fintype.card T := (div_le_div_iff₀ hpos' hpos).mpr hsize
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hsize' 1) hB).trans ?_
  have hu : ∑ a : S → T, (B - if ¬ Function.Injective a then B else 0) ≤ ∑ a, f a := by
    refine sum_le_sum fun a _ => ?_
    by_cases ha : Function.Injective a
    · simpa [ha] using h a ha
    · simpa [ha] using hf a
  rw [sum_sub_distrib, ← sum_filter] at hu
  simp only [sum_const, card_univ, nsmul_eq_mul] at hu
  simp only [expectation, uniformVec_apply, ← mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
  change (1 - (bad.card : ℝ) / Fintype.card (S → T)) * B ≤
    1 / Fintype.card (S → T) * ((Fintype.card (S → T) : ℝ) * B - bad.card * B)
  apply le_of_eq
  field_simp

/-- The product of uniform measures gives the uniform vector on label lists. -/
theorem measureReal_uniform_tags [MeasurableSpace T] [MeasurableSingletonClass T]
    (a : S → T) :
    (Measure.pi (fun _ : S => toMeasure (uniformVec T) isProbVec_uniformVec)).real {a} =
      uniformVec (S → T) a := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp only [← measureReal_def, toMeasure_real_singleton, uniformVec_apply, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, div_pow, one_pow]

end WeightedMeans.Foundations.Probability
