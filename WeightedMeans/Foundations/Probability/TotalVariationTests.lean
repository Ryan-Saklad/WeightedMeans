module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Bernoulli
public import WeightedMeans.Foundations.Probability.Channel

@[expose] public section

/-! # Total variation, tests and events for finite masses

For finite real vectors `p q : α → ℝ` the shared total variation is
`totalVariation p q = (∑ a, |p a - q a|) / 2`. This file proves the facts that
read it as the power of a test. Most statements need only that `p` and `q` have
the same total (`∑ p = ∑ q`); none needs normalization unless it says so.

* Positive parts: `∑ a, max (p a - q a) 0 = totalVariation p q + (∑ p - ∑ q) / 2`
  (`sum_max_sub_zero_eq`), so for equal totals total variation is the positive
  mass of `p - q` (`totalVariation_eq_sum_max_sub`, `totalVariation_eq_sum_filter`).
  `totalVariation_eq_zero_iff`: total variation vanishes exactly when `p = q`.
* Tests: a test `t` with values in `[0, 1]` has advantage
  `expectation p t - expectation q t` at most the total variation
  (`expectation_sub_le_totalVariation`, `abs_expectation_sub_le_totalVariation`);
  any test that is `1` where `p > q` and `0` where `p < q` attains it
  (`expectation_sub_eq_totalVariation_of_sign`), so total variation is the
  largest advantage (`isGreatest_expectation_sub`). A function with values in
  `[lo, hi]` moves by at most `(hi - lo)` times the total variation
  (`abs_expectation_sub_le_mul_totalVariation`), and a vector-valued function
  whose values lie within distance `D` of each other moves by at most
  `D * totalVariation p q` (`norm_sum_sub_smul_le`).
* Events: `expectation p (s.indicator 1) = eventMass p s`, so every event moves
  by at most the total variation (`abs_eventMass_sub_le_totalVariation`) and the
  event `{q < p}` attains it (`isGreatest_eventMass_sub`). The union bound for
  nonnegative masses is `eventMass_union_le`, `eventMass_biUnion_le` and
  `eventMass_iUnion_le`; the second Bonferroni inequality, subtracting the pairwise
  intersections, is `eventMass_biUnion_bonferroni`.
* Maps: total variation does not increase under `pushMass`
  (`totalVariation_pushMass_le`), with equality exactly when `p - q` keeps one
  sign on every fiber (`totalVariation_pushMass_eq_iff`), in particular for an
  injective map.
* Joint laws: `totalVariation_jointMass` writes the distance between two joint
  tables with a common input law as the input-weighted row distance; for
  graphs, the laws of `(X, f X)` and `(X, g X)` are at total variation
  `eventMass p {f ≠ g}` (`totalVariation_pushMass_graph_eq_eventMass`), which
  bounds the distance between the laws of `f X` and `g X`.
* Binary laws: for equal totals on `Bool` or `Fin 2` total variation is the gap
  at either coordinate.

Everything is exact real arithmetic on finite types. -/

namespace WeightedMeans.Foundations.Probability

open Finset
open WeightedMeans.Foundations.Decision (expectation)

variable {α : Type*} [Fintype α]

section PositivePart

/-- The positive parts of `p - q` sum to the total variation plus half the
difference of the totals. -/
theorem sum_max_sub_zero_eq (p q : α → ℝ) :
    ∑ a, max (p a - q a) 0 = totalVariation p q + ((∑ a, p a) - ∑ a, q a) / 2 := by
  have h (a : α) : max (p a - q a) 0 = (|p a - q a| + (p a - q a)) / 2 := by
    rcases le_total 0 (p a - q a) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h, totalVariation, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- For equal totals, total variation is the positive mass of `p - q`. -/
theorem totalVariation_eq_sum_max_sub {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    totalVariation p q = ∑ a, max (p a - q a) 0 := by
  rw [sum_max_sub_zero_eq, mass, sub_self, zero_div, add_zero]

/-- For equal totals, total variation is the sum of `p - q` over the cells where
`p` exceeds `q`. -/
theorem totalVariation_eq_sum_filter {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    totalVariation p q = ∑ a ∈ univ.filter (fun a => q a < p a), (p a - q a) := by
  rw [totalVariation_eq_sum_max_sub mass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h.le)
  · exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))

/-- Total variation vanishes exactly at equal vectors. -/
theorem totalVariation_eq_zero_iff {p q : α → ℝ} : totalVariation p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hs : ∑ a, |p a - q a| = 0 := by
      unfold totalVariation at h
      linarith
    funext a
    exact sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => abs_nonneg (p a - q a)).mp hs a (mem_univ a)))
  · rintro rfl
    exact totalVariation_self p

/-- Total variation is positive exactly at distinct vectors. -/
theorem totalVariation_pos_iff {p q : α → ℝ} : 0 < totalVariation p q ↔ p ≠ q := by
  constructor
  · intro h e
    rw [e, totalVariation_self] at h
    exact lt_irrefl _ h
  · intro h
    exact lt_of_le_of_ne (totalVariation_nonneg p q) (Ne.symm (mt totalVariation_eq_zero_iff.mp h))

/-- For nonnegative vectors, total variation is at most the average total. -/
theorem totalVariation_le_half_sum_add {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    totalVariation p q ≤ ((∑ a, p a) + ∑ a, q a) / 2 := by
  unfold totalVariation
  rw [← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun a _ =>
    abs_sub_le_iff.mpr ⟨by linarith [hq a], by linarith [hp a]⟩

/-- Probability vectors are at total variation at most one. -/
theorem totalVariation_le_one {p q : α → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    totalVariation p q ≤ 1 := by
  have h := totalVariation_le_half_sum_add hp.nonneg hq.nonneg
  rw [hp.sum_eq_one, hq.sum_eq_one] at h
  linarith

/-- A probability vector is at total variation `1 - p a` from the point mass at `a`. -/
theorem totalVariation_dirac [DecidableEq α] {p : α → ℝ} (hp : IsProbVec p) (a : α) :
    totalVariation p (fun b => if b = a then 1 else 0) = 1 - p a := by
  have mass : ∑ b, (if b = a then (1 : ℝ) else 0) = ∑ b, p b := by
    rw [hp.sum_eq_one]
    simp
  rw [totalVariation_comm, totalVariation_eq_sum_max_sub mass, Finset.sum_eq_single a]
  · rw [ite_eq_left rfl, max_eq_left (sub_nonneg.mpr (hp.le_one a))]
  · intro b _ hb
    rw [ite_eq_right hb, zero_sub, max_eq_right (neg_nonpos.mpr (hp.nonneg b))]
  · simp

end PositivePart

section Tests

/-- A test with values in `[0, c]` separates `p` from `q` by at most `c` times
the positive mass of `p - q`. -/
theorem expectation_sub_le_mul_sum_max {p q g : α → ℝ} {c : ℝ}
    (hg : ∀ a, g a ∈ Set.Icc 0 c) :
    expectation p g - expectation q g ≤ c * ∑ a, max (p a - q a) 0 := by
  simp only [expectation, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨g0, gc⟩ := hg a
  rcases le_total 0 (p a - q a) with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    nlinarith

/-- A `[0, 1]`-valued test has advantage at most the positive mass of `p - q`. -/
theorem expectation_sub_le_sum_max {p q t : α → ℝ} (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ ∑ a, max (p a - q a) 0 := by
  simpa using expectation_sub_le_mul_sum_max (p := p) (q := q) ht

/-- A `[0, 1]`-valued test has advantage at most the total variation plus half
the difference of the totals. -/
theorem expectation_sub_le_totalVariation_add {p q t : α → ℝ} (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ totalVariation p q + ((∑ a, p a) - ∑ a, q a) / 2 :=
  (expectation_sub_le_sum_max ht).trans_eq (sum_max_sub_zero_eq p q)

/-- For equal totals, a `[0, 1]`-valued test has advantage at most the total
variation. -/
theorem expectation_sub_le_totalVariation {p q t : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ totalVariation p q := by
  have h := expectation_sub_le_totalVariation_add (p := p) (q := q) ht
  rwa [mass, sub_self, zero_div, add_zero] at h

/-- For equal totals, a `[0, 1]`-valued test separates the two laws by at most
their total variation, in either direction. -/
theorem abs_expectation_sub_le_totalVariation {p q t : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    |expectation p t - expectation q t| ≤ totalVariation p q := by
  rw [abs_le]
  constructor
  · have h := expectation_sub_le_totalVariation (p := q) (q := p) mass.symm ht
    rw [totalVariation_comm] at h
    linarith
  · exact expectation_sub_le_totalVariation mass ht

/-- For equal totals, a test that is `1` where `p > q` and `0` where `p < q`
has advantage exactly the total variation. Its values elsewhere are free. -/
theorem expectation_sub_eq_totalVariation_of_sign {p q t : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (on : ∀ a, q a < p a → t a = 1) (off : ∀ a, p a < q a → t a = 0) :
    expectation p t - expectation q t = totalVariation p q := by
  rw [totalVariation_eq_sum_max_sub mass]
  simp only [expectation, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy (p a) (q a) with h | h | h
  · rw [off a h, max_eq_right (by linarith)]
    ring
  · rw [h]
    simp
  · rw [on a h, max_eq_left (by linarith)]
    ring

/-- For equal totals, total variation is the largest advantage of a
`[0, 1]`-valued test, attained by the indicator of `{q < p}`. -/
theorem isGreatest_expectation_sub {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    IsGreatest {r | ∃ t : α → ℝ, (∀ a, t a ∈ Set.Icc 0 1) ∧
      r = expectation p t - expectation q t} (totalVariation p q) := by
  refine ⟨⟨fun a => if q a < p a then 1 else 0, fun a => ?_, ?_⟩, ?_⟩
  · by_cases h : q a < p a <;> simp [h]
  · exact (expectation_sub_eq_totalVariation_of_sign mass (fun a h => ite_eq_left h)
      (fun a h => ite_eq_right (not_lt.mpr h.le))).symm
  · rintro r ⟨t, ht, rfl⟩
    exact expectation_sub_le_totalVariation mass ht

/-- For equal totals, a function with values in `[lo, hi]` has expectations that
differ by at most `(hi - lo)` times the total variation. -/
theorem expectation_sub_le_mul_totalVariation {p q f : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    {lo hi : ℝ} (hf : ∀ a, f a ∈ Set.Icc lo hi) :
    expectation p f - expectation q f ≤ (hi - lo) * totalVariation p q := by
  have shift (w : α → ℝ) :
      expectation w (fun a => f a - lo) = expectation w f - lo * ∑ a, w a := by
    simp only [expectation, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h := expectation_sub_le_mul_sum_max (p := p) (q := q) (g := fun a => f a - lo)
    (c := hi - lo) fun a => ⟨sub_nonneg.mpr (hf a).1, sub_le_sub_right (hf a).2 lo⟩
  rw [shift, shift, mass, ← totalVariation_eq_sum_max_sub mass] at h
  linarith

/-- For equal totals, a function with values in `[lo, hi]` has expectations that
differ, in absolute value, by at most `(hi - lo)` times the total variation. -/
theorem abs_expectation_sub_le_mul_totalVariation {p q f : α → ℝ}
    (mass : ∑ a, p a = ∑ a, q a) {lo hi : ℝ} (hf : ∀ a, f a ∈ Set.Icc lo hi) :
    |expectation p f - expectation q f| ≤ (hi - lo) * totalVariation p q := by
  rw [abs_le]
  constructor
  · have h := expectation_sub_le_mul_totalVariation (p := q) (q := p) mass.symm hf
    rw [totalVariation_comm] at h
    linarith
  · exact expectation_sub_le_mul_totalVariation mass hf

/-- Vector form: for equal totals and a function `v` into a normed space whose
values lie within distance `D` of each other,
`‖∑ a, (p a - q a) • v a‖ ≤ D * totalVariation p q`. With `E = ℝ` this is the
scalar bound with `D = hi - lo`. -/
theorem norm_sum_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) {v : α → E} {D : ℝ}
    (hv : ∀ a b, ‖v a - v b‖ ≤ D) :
    ‖∑ a, (p a - q a) • v a‖ ≤ D * totalVariation p q := by
  rcases (totalVariation_nonneg p q).eq_or_lt with h0 | hpos
  · have hpq : p = q := totalVariation_eq_zero_iff.mp h0.symm
    subst hpq
    simp
  set T := totalVariation p q with hT
  set P : α → ℝ := fun a => max (p a - q a) 0 with hPdef
  set N : α → ℝ := fun a => max (q a - p a) 0 with hNdef
  have hP : ∑ a, P a = T := (totalVariation_eq_sum_max_sub mass).symm
  have hN : ∑ a, N a = T := by
    rw [hT, totalVariation_comm]
    exact (totalVariation_eq_sum_max_sub mass.symm).symm
  have P0 (a : α) : 0 ≤ P a := le_max_right _ _
  have N0 (a : α) : 0 ≤ N a := le_max_right _ _
  have hd (a : α) : p a - q a = P a - N a := by
    simp only [hPdef, hNdef]
    rcases le_total 0 (p a - q a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
  have first : ∑ a, ∑ b, (P a * N b) • v a = T • ∑ a, P a • v a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hN, Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, mul_comm]
  have second : ∑ a, ∑ b, (P a * N b) • v b = T • ∑ b, N b • v b := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hP, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
  have key : T • ∑ a, (p a - q a) • v a = ∑ a, ∑ b, (P a * N b) • (v a - v b) := by
    simp only [smul_sub, Finset.sum_sub_distrib, first, second, hd, sub_smul]
  have bound : T * ‖∑ a, (p a - q a) • v a‖ ≤ T * (D * T) := by
    calc T * ‖∑ a, (p a - q a) • v a‖ = ‖T • ∑ a, (p a - q a) • v a‖ := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le]
      _ = ‖∑ a, ∑ b, (P a * N b) • (v a - v b)‖ := by rw [key]
      _ ≤ ∑ a, ∑ b, ‖(P a * N b) • (v a - v b)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a, ∑ b, P a * N b * D := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (P0 a) (N0 b))]
          exact mul_le_mul_of_nonneg_left (hv a b) (mul_nonneg (P0 a) (N0 b))
      _ = (∑ a, P a) * ((∑ b, N b) * D) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = T * (D * T) := by rw [hP, hN]; ring
  exact le_of_mul_le_mul_left bound hpos

end Tests

section Events

/-- The expectation of an event's indicator is the event's mass. -/
theorem expectation_indicator (p : α → ℝ) (s : Set α) :
    expectation p (s.indicator fun _ => 1) = eventMass p s := by
  classical
  rw [expectation, eventMass_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ s <;> simp [h]

/-- The expectation of a `0`/`1` predicate is the mass of the set where it holds. -/
theorem expectation_ite_one_zero (p : α → ℝ) (P : α → Prop) [DecidablePred P] :
    expectation p (fun a => if P a then 1 else 0) = eventMass p {a | P a} := by
  rw [← expectation_indicator]
  congr 1
  funext a
  by_cases h : P a <;> simp [h]

theorem eventMass_singleton (p : α → ℝ) (a : α) : eventMass p {a} = p a := by
  classical
  rw [eventMass_def]
  simp

theorem eventMass_coe_finset (p : α → ℝ) (s : Finset α) :
    eventMass p (s : Set α) = ∑ a ∈ s, p a := by
  classical
  rw [eventMass_def, ← Finset.sum_filter]
  congr 1
  ext a
  simp

omit [Fintype α] in
private theorem indicator_mem_Icc (s : Set α) (a : α) :
    s.indicator (fun _ => (1 : ℝ)) a ∈ Set.Icc 0 1 := by
  by_cases h : a ∈ s <;> simp [h]

/-- An event moves by at most the positive mass of `p - q`. -/
theorem eventMass_sub_le_sum_max (p q : α → ℝ) (s : Set α) :
    eventMass p s - eventMass q s ≤ ∑ a, max (p a - q a) 0 := by
  rw [← expectation_indicator, ← expectation_indicator]
  exact expectation_sub_le_sum_max (indicator_mem_Icc s)

/-- An event moves by at most the total variation plus half the difference of
the totals. -/
theorem eventMass_sub_le_totalVariation_add (p q : α → ℝ) (s : Set α) :
    eventMass p s - eventMass q s ≤ totalVariation p q + ((∑ a, p a) - ∑ a, q a) / 2 :=
  (eventMass_sub_le_sum_max p q s).trans_eq (sum_max_sub_zero_eq p q)

/-- For equal totals, every event moves by at most the total variation. -/
theorem eventMass_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Set α) : eventMass p s - eventMass q s ≤ totalVariation p q := by
  rw [← expectation_indicator, ← expectation_indicator]
  exact expectation_sub_le_totalVariation mass (indicator_mem_Icc s)

/-- For equal totals, every event moves by at most the total variation, in
absolute value. -/
theorem abs_eventMass_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Set α) : |eventMass p s - eventMass q s| ≤ totalVariation p q := by
  rw [← expectation_indicator, ← expectation_indicator]
  exact abs_expectation_sub_le_totalVariation mass (indicator_mem_Icc s)

/-- For equal totals, the mass of a finite set of cells moves by at most the
total variation. -/
theorem sum_sub_sum_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Finset α) : ∑ a ∈ s, p a - ∑ a ∈ s, q a ≤ totalVariation p q := by
  rw [← eventMass_coe_finset, ← eventMass_coe_finset]
  exact eventMass_sub_le_totalVariation mass _

/-- For equal totals, each cell moves by at most the total variation. -/
theorem abs_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) (a : α) :
    |p a - q a| ≤ totalVariation p q := by
  rw [← eventMass_singleton p, ← eventMass_singleton q]
  exact abs_eventMass_sub_le_totalVariation mass _

/-- For equal totals, the event `{q < p}` moves by exactly the total variation. -/
theorem eventMass_sub_eq_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    eventMass p {a | q a < p a} - eventMass q {a | q a < p a} = totalVariation p q := by
  classical
  rw [← expectation_ite_one_zero, ← expectation_ite_one_zero]
  exact expectation_sub_eq_totalVariation_of_sign mass (fun a h => ite_eq_left h)
    (fun a h => ite_eq_right (not_lt.mpr h.le))

/-- For equal totals, total variation is the largest change of an event's mass. -/
theorem isGreatest_eventMass_sub {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    IsGreatest {r | ∃ s : Set α, r = eventMass p s - eventMass q s} (totalVariation p q) :=
  ⟨⟨_, (eventMass_sub_eq_totalVariation mass).symm⟩, by
    rintro r ⟨s, rfl⟩
    exact eventMass_sub_le_totalVariation mass s⟩

/-- Inclusion–exclusion for two events, for any masses. -/
theorem eventMass_union_add_inter (p : α → ℝ) (s t : Set α) :
    eventMass p (s ∪ t) + eventMass p (s ∩ t) = eventMass p s + eventMass p t := by
  classical
  simp only [eventMass_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]

/-- The union bound for two events under nonnegative masses. -/
theorem eventMass_union_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (s t : Set α) :
    eventMass p (s ∪ t) ≤ eventMass p s + eventMass p t := by
  have h := eventMass_union_add_inter p s t
  have h0 := eventMass_nonneg hp (s ∩ t)
  linarith

/-- The union bound over a finite family of events under nonnegative masses. -/
theorem eventMass_biUnion_le {ι : Type*} {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (I : Finset ι)
    (s : ι → Set α) : eventMass p (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, eventMass p (s i) := by
  classical
  refine Finset.induction_on I (by simp) ?_
  intro i I hi ih
  rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
  exact (eventMass_union_le hp _ _).trans (add_le_add le_rfl ih)

/-- The union bound over a finite index type under nonnegative masses. -/
theorem eventMass_iUnion_le {ι : Type*} [Fintype ι] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (s : ι → Set α) : eventMass p (⋃ i, s i) ≤ ∑ i, eventMass p (s i) := by
  simpa using eventMass_biUnion_le hp Finset.univ s

open Classical in
private theorem sum_eventMass_eq_sum_card_mul {ι : Type*} (p : α → ℝ) (F : Finset ι)
    (E : ι → Set α) :
    (∑ j ∈ F, eventMass p (E j)) = ∑ w, ((F.filter (fun j => w ∈ E j)).card : ℝ) * p w := by
  simp_rw [eventMass_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter]
  simp

/-- The second Bonferroni inequality: under nonnegative masses the union of a finite
family of events has mass at least the sum of the event masses minus the sum of the
pairwise intersection masses (each unordered pair once, written as half the sum over
ordered pairs of distinct indices). -/
theorem eventMass_biUnion_bonferroni {ι : Type*} [DecidableEq ι] {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (F : Finset ι) (E : ι → Set α) :
    (∑ j ∈ F, eventMass p (E j)) - (∑ t ∈ F.offDiag, eventMass p (E t.1 ∩ E t.2)) / 2 ≤
      eventMass p (⋃ j ∈ F, E j) := by
  classical
  let seen (w : α) := F.filter fun j => w ∈ E j
  have union_iff (w : α) : w ∈ (⋃ j ∈ F, E j) ↔ (seen w).Nonempty := by
    simp only [Set.mem_iUnion, seen, Finset.Nonempty, Finset.mem_filter, exists_prop]
  have pairMass :
      (∑ t ∈ F.offDiag, eventMass p (E t.1 ∩ E t.2)) =
        ∑ w, ((seen w).offDiag.card : ℝ) * p w := by
    rw [sum_eventMass_eq_sum_card_mul p F.offDiag (fun t => E t.1 ∩ E t.2)]
    refine Finset.sum_congr rfl fun w _ => ?_
    apply congrArg (fun c : ℕ => (c : ℝ) * p w)
    apply congrArg Finset.card
    ext j
    simp only [Finset.mem_filter, Finset.mem_offDiag, seen, Set.mem_inter_iff]
    tauto
  rw [sum_eventMass_eq_sum_card_mul p F E, pairMass]
  simp only [eventMass_def, union_iff]
  change (∑ w, ((seen w).card : ℝ) * p w) -
    (∑ w, ((seen w).offDiag.card : ℝ) * p w) / 2 ≤
      ∑ w, (if (seen w).Nonempty then p w else 0)
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hs : (seen w).Nonempty
  · rw [ite_eq_left hs]
    have positive : 0 < (seen w).card := Finset.card_pos.mpr hs
    have count : ((seen w).offDiag.card : ℝ) = ((seen w).card : ℝ) ^ 2 - (seen w).card := by
      rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, pow_two]
    have bound : ((seen w).card : ℝ) - ((seen w).offDiag.card : ℝ) / 2 ≤ 1 := by
      rw [count]
      by_cases one : (seen w).card = 1
      · norm_num [one]
      · have two : (2 : ℝ) ≤ (seen w).card := by
          exact_mod_cast (show 2 ≤ (seen w).card by omega)
        have fac : 0 ≤ (((seen w).card : ℝ) - 1) * (((seen w).card : ℝ) - 2) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [fac]
    calc
      _ = (((seen w).card : ℝ) - ((seen w).offDiag.card : ℝ) / 2) * p w := by ring
      _ ≤ 1 * p w := mul_le_mul_of_nonneg_right bound (hp w)
      _ = _ := one_mul _
  · have empty : seen w = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [empty]

end Events

section Push

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] in
private theorem pushMass_sub (f : α → β) (p q : α → ℝ) (b : β) :
    pushMass f p b - pushMass f q b = pushMass f (fun a => p a - q a) b := by
  simp only [pushMass, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

omit [Fintype β] in
private theorem abs_pushMass_le (f : α → β) (d : α → ℝ) (b : β) :
    |pushMass f d b| ≤ pushMass f (fun a => |d a|) b := by
  unfold pushMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  split_ifs <;> simp

/-- If `g` takes a positive and a negative value, `|∑ g| < ∑ |g|`. -/
private theorem abs_sum_lt_sum_abs {g : α → ℝ} {x y : α} (hx : 0 < g x) (hy : g y < 0) :
    |∑ a, g a| < ∑ a, |g a| := by
  have hsplit (a : α) : g a = max (g a) 0 - max (-g a) 0 := by
    rcases le_total 0 (g a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have habs (a : α) : |g a| = max (g a) 0 + max (-g a) 0 := by
    rcases le_total 0 (g a) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have A : g x ≤ ∑ a, max (g a) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (g a) 0)
      (fun a _ => le_max_right _ _) (mem_univ x))
  have B : -g y ≤ ∑ a, max (-g a) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (-g a) 0)
      (fun a _ => le_max_right _ _) (mem_univ y))
  rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun a _ => habs a, Finset.sum_add_distrib]
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- If any two values of `g` have a nonnegative product, `|∑ g| = ∑ |g|`. -/
private theorem abs_sum_eq_sum_abs_of_sign {g : α → ℝ} (h : ∀ x y, 0 ≤ g x * g y) :
    |∑ a, g a| = ∑ a, |g a| := by
  by_cases hpos : ∃ x, 0 < g x
  · obtain ⟨x, hx⟩ := hpos
    have g0 (a : α) : 0 ≤ g a := (mul_nonneg_iff_of_pos_left hx).mp (h x a)
    rw [abs_of_nonneg (Finset.sum_nonneg fun a _ => g0 a)]
    exact Finset.sum_congr rfl fun a _ => (abs_of_nonneg (g0 a)).symm
  · simp only [not_exists, not_lt] at hpos
    rw [abs_of_nonpos (Finset.sum_nonpos fun a _ => hpos a), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => (abs_of_nonpos (hpos a)).symm

/-- Total variation does not increase under a map. No hypothesis on the masses. -/
theorem totalVariation_pushMass_le (f : α → β) (p q : α → ℝ) :
    totalVariation (pushMass f p) (pushMass f q) ≤ totalVariation p q := by
  unfold totalVariation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc ∑ b, |pushMass f p b - pushMass f q b|
      ≤ ∑ b, pushMass f (fun a => |p a - q a|) b :=
        Finset.sum_le_sum fun b _ => by rw [pushMass_sub]; exact abs_pushMass_le f _ b
    _ = ∑ a, |p a - q a| := pushMass_sum f _

/-- A map preserves total variation exactly when `p - q` has one sign on each
fiber: any two points with the same image have `(p - q)` values of nonnegative
product. -/
theorem totalVariation_pushMass_eq_iff (f : α → β) (p q : α → ℝ) :
    totalVariation (pushMass f p) (pushMass f q) = totalVariation p q ↔
      ∀ x y, f x = f y → 0 ≤ (p x - q x) * (p y - q y) := by
  set d : α → ℝ := fun a => p a - q a with hd
  -- the fiber of `b`, written over the whole type
  let e (b : β) (a : α) : ℝ := if f a = b then d a else 0
  have hpush (b : β) : pushMass f p b - pushMass f q b = ∑ a, e b a := pushMass_sub f p q b
  have habs (b : β) : pushMass f (fun a => |d a|) b = ∑ a, |e b a| := by
    unfold pushMass
    exact Finset.sum_congr rfl fun a _ => by simp only [e]; split_ifs <;> simp
  have htotal : ∑ b, ∑ a, |e b a| = ∑ a, |d a| := by
    simp only [← habs]
    exact pushMass_sum f _
  have hslack (b : β) : |∑ a, e b a| ≤ ∑ a, |e b a| := Finset.abs_sum_le_sum_abs _ _
  constructor
  · intro heq x y hxy
    by_contra hneg
    rw [not_le] at hneg
    -- every fiber has zero slack
    have hsum : ∑ b, (∑ a, |e b a| - |∑ a, e b a|) = 0 := by
      have h2 : ∑ b, |pushMass f p b - pushMass f q b| = ∑ a, |d a| := by
        unfold totalVariation at heq
        linarith
      rw [Finset.sum_sub_distrib, htotal]
      simp only [← hpush]
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sub_nonneg.mpr (hslack b)).mp
      hsum (f x) (mem_univ _)
    have hex : e (f x) x = d x := ite_eq_left rfl
    have hey : e (f x) y = d y := ite_eq_left hxy.symm
    rcases lt_or_gt_of_ne (mul_ne_zero_iff.mp hneg.ne).1 with hxn | hxp
    · have hyp : 0 < d y := by nlinarith
      have := abs_sum_lt_sum_abs (g := e (f x)) (x := y) (y := x) (by rw [hey]; exact hyp)
        (by rw [hex]; exact hxn)
      linarith
    · have hyn : d y < 0 := by nlinarith
      have := abs_sum_lt_sum_abs (g := e (f x)) (x := x) (y := y) (by rw [hex]; exact hxp)
        (by rw [hey]; exact hyn)
      linarith
  · intro h
    unfold totalVariation
    congr 1
    calc ∑ b, |pushMass f p b - pushMass f q b| = ∑ b, ∑ a, |e b a| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hpush]
          refine abs_sum_eq_sum_abs_of_sign fun x y => ?_
          simp only [e]
          split_ifs with hx hy hy
          · exact h x y (hx.trans hy.symm)
          · simp
          · simp
          · simp
      _ = ∑ a, |p a - q a| := htotal

/-- An injective map preserves total variation. -/
theorem totalVariation_pushMass_of_injective {f : α → β} (hf : Function.Injective f)
    (p q : α → ℝ) : totalVariation (pushMass f p) (pushMass f q) = totalVariation p q :=
  (totalVariation_pushMass_eq_iff f p q).mpr fun x y hxy => by
    rw [hf hxy]
    exact mul_self_nonneg _

end Push

section Joint

variable {β : Type*} [Fintype β]

/-- Two joint tables with a common input law are at total variation the
input-weighted average of the row distances. -/
theorem totalVariation_jointMass (p : α → ℝ) (K L : α → β → ℝ) :
    totalVariation (Function.uncurry (jointMass p K)) (Function.uncurry (jointMass p L)) =
      ∑ a, |p a| * totalVariation (K a) (L a) := by
  simp only [totalVariation, Fintype.sum_prod_type, Function.uncurry_apply_pair, jointMass,
    ← mul_sub, abs_mul, ← Finset.mul_sum]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _

/-- Point masses at `b` and `c` are at total variation `0` or `1`. -/
theorem totalVariation_indicator_rows [DecidableEq β] (b c : β) :
    totalVariation (fun y => if b = y then (1 : ℝ) else 0) (fun y => if c = y then 1 else 0) =
      if b = c then 0 else 1 := by
  split_ifs with h
  · rw [h, totalVariation_self]
  · have mass : ∑ y, (if b = y then (1 : ℝ) else 0) = ∑ y, if c = y then 1 else 0 := by simp
    rw [totalVariation_eq_sum_max_sub mass, Finset.sum_eq_single b]
    · simp [Ne.symm h]
    · intro y _ hy
      rw [ite_eq_right (Ne.symm hy), zero_sub, max_eq_right]
      split_ifs <;> norm_num
    · simp

variable [DecidableEq α] [DecidableEq β]

omit [Fintype β] in
/-- The image of `p` under the graph `a ↦ (a, f a)` is the joint table of `p`
with the point-mass rows of `f`. -/
theorem pushMass_graph (f : α → β) (p : α → ℝ) :
    pushMass (fun a => (a, f a)) p =
      Function.uncurry (jointMass p fun a b => if f a = b then 1 else 0) := by
  funext ⟨x, y⟩
  simp only [Function.uncurry_apply_pair, jointMass, pushMass]
  rw [Finset.sum_eq_single x]
  · by_cases h : f x = y <;> simp [h]
  · intro a _ hax
    simp [Prod.ext_iff, hax]
  · simp

/-- The laws of `(X, f X)` and `(X, g X)` for `X ∼ p` are at total variation
`∑ |p a|` over the points where `f` and `g` disagree. No hypothesis on `p`. -/
theorem totalVariation_pushMass_graph (f g : α → β) (p : α → ℝ) :
    totalVariation (pushMass (fun a => (a, f a)) p) (pushMass (fun a => (a, g a)) p) =
      ∑ a, if f a = g a then 0 else |p a| := by
  rw [pushMass_graph, pushMass_graph, totalVariation_jointMass]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [totalVariation_indicator_rows]
  split_ifs <;> simp

/-- For nonnegative `p`, the laws of `(X, f X)` and `(X, g X)` are at total
variation the mass of `{f ≠ g}`. -/
theorem totalVariation_pushMass_graph_eq_eventMass (f g : α → β) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    totalVariation (pushMass (fun a => (a, f a)) p) (pushMass (fun a => (a, g a)) p) =
      eventMass p {a | f a ≠ g a} := by
  rw [totalVariation_pushMass_graph, eventMass_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a = g a <;> simp [h, abs_of_nonneg (hp a)]

/-- For a probability vector, the laws of `(X, f X)` and `(X, g X)` are at total
variation one minus the probability that `f X = g X`. -/
theorem totalVariation_pushMass_graph_eq_one_sub {f g : α → β} {p : α → ℝ}
    (hp : IsProbVec p) :
    totalVariation (pushMass (fun a => (a, f a)) p) (pushMass (fun a => (a, g a)) p) =
      1 - eventMass p {a | f a = g a} := by
  rw [totalVariation_pushMass_graph_eq_eventMass f g hp.nonneg, ← hp.sum_eq_one,
    ← eventMass_add_compl p {a | f a = g a}]
  have : ({a | f a = g a} : Set α)ᶜ = {a | f a ≠ g a} := by
    ext a
    simp
  rw [this]
  ring

/-- Two readouts `f` and `g` of one law are at total variation at most the
absolute mass where they disagree. No hypothesis on `p`. -/
theorem totalVariation_pushMass_le_sum_ne (f g : α → β) (p : α → ℝ) :
    totalVariation (pushMass f p) (pushMass g p) ≤ ∑ a, if f a = g a then 0 else |p a| := by
  have hf : pushMass f p = pushMass Prod.snd (pushMass (fun a => (a, f a)) p) := by
    rw [pushMass_comp]
    rfl
  have hg : pushMass g p = pushMass Prod.snd (pushMass (fun a => (a, g a)) p) := by
    rw [pushMass_comp]
    rfl
  rw [hf, hg, ← totalVariation_pushMass_graph]
  exact totalVariation_pushMass_le _ _ _

/-- For nonnegative `p`, two readouts `f` and `g` of one law are at total
variation at most the mass of `{f ≠ g}`. -/
theorem totalVariation_pushMass_le_eventMass_ne (f g : α → β) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) :
    totalVariation (pushMass f p) (pushMass g p) ≤ eventMass p {a | f a ≠ g a} := by
  rw [← totalVariation_pushMass_graph_eq_eventMass f g hp, totalVariation_pushMass_graph]
  exact totalVariation_pushMass_le_sum_ne f g p

end Joint

section Binary

/-- On `Bool`, two vectors with equal totals are at total variation the gap at
either coordinate. -/
theorem totalVariation_bool {p q : Bool → ℝ} (mass : ∑ b, p b = ∑ b, q b) (b : Bool) :
    totalVariation p q = |p b - q b| := by
  rw [Fintype.sum_bool, Fintype.sum_bool] at mass
  have h : p false - q false = -(p true - q true) := by linarith
  rw [totalVariation, Fintype.sum_bool, h, abs_neg]
  cases b
  · rw [h, abs_neg]
    ring
  · ring

/-- On `Fin 2`, two vectors with equal totals are at total variation the gap at
either coordinate. -/
theorem totalVariation_fin_two {p q : Fin 2 → ℝ} (mass : ∑ i, p i = ∑ i, q i) (i : Fin 2) :
    totalVariation p q = |p i - q i| := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at mass
  have h : p 1 - q 1 = -(p 0 - q 0) := by linarith
  rw [totalVariation, Fin.sum_univ_two, h, abs_neg]
  fin_cases i
  · simp only [Fin.zero_eta]
    ring
  · simp only [Fin.mk_one]
    rw [h, abs_neg]
    ring

/-- A vector on `Bool` with total one is the Bernoulli law of its mass at `true`. -/
theorem eq_bernoulliVec_of_sum_eq_one {p : Bool → ℝ} (h : ∑ b, p b = 1) :
    p = bernoulliVec (p true) := by
  rw [Fintype.sum_bool] at h
  funext b
  cases b
  · rw [bernoulliVec_apply_false]
    linarith
  · rfl

end Binary

end WeightedMeans.Foundations.Probability
