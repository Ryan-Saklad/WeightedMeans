module

public import WeightedMeans.Foundations.Probability.Coupling
public import WeightedMeans.Foundations.Probability.Vector
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Real

/-! # Vectors, PMFs and measures on a finite type

The same finite law appears in this library as a real vector, a Mathlib `PMF`
and a `Measure`. This file converts between them once, so that no caller has to
reprove a normalisation.

* `toPMF p hp` and `toMeasure p hp` turn a probability vector into a `PMF` and a
  probability measure; `toMeasure_real_singleton` and `toMeasure_real` read the
  masses back.
* `ofPMF μ` is the vector of atom masses `(μ a).toReal` of a `PMF`; it is a
  probability vector on a finite type, and `ofPMF_toPMF`, `toPMF_ofPMF` are the
  round trips. `ofPMF_map` turns `PMF.map` into `pushMass`.
* `IsFullSupportMeasure μ`: every singleton has nonzero mass, with the
  equivalent spellings `0 < μ {a}` and `0 < μ.real {a}`. Positive real atom
  masses alone give full support (`IsFullSupportMeasure.of_real_pos`) and, on a
  finite type, a finite measure (`isFiniteMeasure_of_real_pos`).
* `IsCouplingPMF` and `IsCouplingMeasure`: couplings of PMFs and of measures,
  given by the two marginals of a joint law, and their bridge to `IsCoupling`.
-/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ENNReal Finset

variable {α β : Type*}

section ToPMF

variable [Fintype α]

/-- The `PMF` with atom masses given by a probability vector. -/
noncomputable def toPMF (p : α → ℝ) (hp : IsProbVec p) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.nonneg a), hp.sum_eq_one, ENNReal.ofReal_one])

variable {p : α → ℝ} (hp : IsProbVec p)

@[simp] theorem toPMF_apply (a : α) : toPMF p hp a = ENNReal.ofReal (p a) := rfl

@[simp] theorem toPMF_apply_toReal (a : α) : (toPMF p hp a).toReal = p a :=
  ENNReal.toReal_ofReal (hp.nonneg a)

theorem mem_support_toPMF_iff (a : α) : a ∈ (toPMF p hp).support ↔ 0 < p a := by
  simp [PMF.mem_support_iff]

/-- The probability measure with atom masses given by a probability vector. -/
noncomputable def toMeasure [MeasurableSpace α] (p : α → ℝ) (hp : IsProbVec p) : Measure α :=
  (toPMF p hp).toMeasure

instance isProbabilityMeasure_toMeasure [MeasurableSpace α] : IsProbabilityMeasure (toMeasure p hp) :=
  PMF.toMeasure.isProbabilityMeasure _

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem toMeasure_apply_singleton (a : α) : toMeasure p hp {a} = ENNReal.ofReal (p a) := by
  rw [toMeasure, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), toPMF_apply]

@[simp] theorem toMeasure_real_singleton (a : α) : (toMeasure p hp).real {a} = p a := by
  rw [measureReal_def, toMeasure_apply_singleton, ENNReal.toReal_ofReal (hp.nonneg a)]

/-- The measure of any event is its `eventMass`. -/
theorem toMeasure_real (s : Set α) : (toMeasure p hp).real s = eventMass p s := by
  classical
  rw [measureReal_def, toMeasure, PMF.toMeasure_apply_fintype, eventMass_def,
    ENNReal.toReal_sum (fun a _ => by simp [Set.indicator]; split <;> simp)]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : a ∈ s <;> simp [h, Set.indicator, hp.nonneg a]

theorem toMeasure_real_setOf (P : α → Prop) [DecidablePred P] :
    (toMeasure p hp).real {a | P a} = ∑ a, if P a then p a else 0 := by
  rw [toMeasure_real, eventMass_def]
  rfl

/-- `toMeasure_real_singleton` for callers that write `(toPMF p hp).toMeasure`. -/
@[simp] theorem toPMF_toMeasure_real_singleton (a : α) : (toPMF p hp).toMeasure.real {a} = p a :=
  toMeasure_real_singleton hp a

/-- `toMeasure_real` for callers that write `(toPMF p hp).toMeasure`. -/
theorem toPMF_toMeasure_real (s : Set α) : (toPMF p hp).toMeasure.real s = eventMass p s :=
  toMeasure_real hp s

end ToPMF

section OfPMF

/-- The real vector of atom masses of a `PMF`. -/
noncomputable def ofPMF (μ : PMF α) (a : α) : ℝ := (μ a).toReal

theorem ofPMF_nonneg (μ : PMF α) (a : α) : 0 ≤ ofPMF μ a := ENNReal.toReal_nonneg

theorem sum_ofPMF [Fintype α] (μ : PMF α) : ∑ a, ofPMF μ a = 1 := by
  have norm : ∑ a, μ a = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  unfold ofPMF
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), norm, ENNReal.toReal_one]

theorem isProbVec_ofPMF [Fintype α] (μ : PMF α) : IsProbVec (ofPMF μ) :=
  ⟨ofPMF_nonneg μ, sum_ofPMF μ⟩

theorem ofPMF_injective : Function.Injective (ofPMF : PMF α → α → ℝ) := by
  intro p q eq
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp (congrFun eq a)

theorem ofPMF_pos_iff (μ : PMF α) (a : α) : 0 < ofPMF μ a ↔ a ∈ μ.support := by
  rw [ofPMF, ENNReal.toReal_pos_iff, PMF.mem_support_iff]
  exact ⟨fun h => h.1.ne', fun h => ⟨pos_iff_ne_zero.mpr h, μ.apply_lt_top a⟩⟩

@[simp] theorem ofPMF_toPMF [Fintype α] {p : α → ℝ} (hp : IsProbVec p) :
    ofPMF (toPMF p hp) = p :=
  funext fun a => toPMF_apply_toReal hp a

@[simp] theorem toPMF_ofPMF [Fintype α] (μ : PMF α) : toPMF (ofPMF μ) (isProbVec_ofPMF μ) = μ :=
  ofPMF_injective (ofPMF_toPMF _)

theorem ofPMF_eq_toMeasure_real [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α)
    (a : α) : ofPMF μ a = μ.toMeasure.real {a} := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), ofPMF]

/-- `PMF.map` is `pushMass` on the atom masses. -/
theorem ofPMF_map [Fintype α] [DecidableEq β] (μ : PMF α) (f : α → β) :
    ofPMF (μ.map f) = pushMass f (ofPMF μ) := by
  classical
  funext b
  unfold ofPMF pushMass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases eq : f a = b
    · subst b; simp
    · simp [eq, Ne.symm eq]
  · intro a _
    split <;> simp [μ.apply_ne_top]

end OfPMF

section Measures

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The atom masses of a probability measure on a finite type form a probability vector. -/
theorem isProbVec_measureReal (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbVec (fun a => μ.real {a}) := by
  refine ⟨fun a => measureReal_nonneg, ?_⟩
  simp

/-- Rebuilding a probability measure on a finite type from its atom masses gives it back. -/
theorem toMeasure_measureReal (μ : Measure α) [IsProbabilityMeasure μ] :
    toMeasure (fun a => μ.real {a}) (isProbVec_measureReal μ) = μ := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [toMeasure_apply_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {a})]

end Measures

/-- Pairing every draw of a PMF with a fixed first coordinate puts the PMF on
the fibre over that coordinate. -/
theorem pmf_map_pair_apply {B C : Type*} [DecidableEq B] (p : PMF C) (b b' : B) (c : C) :
    (p.map (fun u => (b, u))) (b', c) = if b' = b then p c else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases eq : b' = b
  · subst b'
    simp only [Prod.mk.injEq, true_and, ↓reduceIte]
    simp
  · simp [eq]

section FullSupport

variable [MeasurableSpace α]

/-- Every point carries positive mass: `μ {a} ≠ 0` for all `a`. On a countable
type with measurable singletons this is full support of `μ`. -/
def IsFullSupportMeasure (μ : Measure α) : Prop := ∀ a, μ {a} ≠ 0

variable {μ : Measure α}

theorem isFullSupportMeasure_iff_pos : IsFullSupportMeasure μ ↔ ∀ a, 0 < μ {a} :=
  forall_congr' fun _ => pos_iff_ne_zero.symm

theorem isFullSupportMeasure_iff_real_pos [IsFiniteMeasure μ] :
    IsFullSupportMeasure μ ↔ ∀ a, 0 < μ.real {a} :=
  forall_congr' fun a => by rw [measureReal_def, ENNReal.toReal_pos_iff]; simp [measure_lt_top,
    pos_iff_ne_zero]

/-- Positive real atom masses give full support, with no finiteness assumption. -/
theorem IsFullSupportMeasure.of_real_pos (h : ∀ a, 0 < μ.real {a}) : IsFullSupportMeasure μ :=
  fun a => (ENNReal.toReal_pos_iff.mp (h a)).1.ne'

/-- On a finite type, positive real atom masses make the measure finite: each atom is
finite, and the whole space is the finite union of its atoms. -/
theorem isFiniteMeasure_of_real_pos [Finite α] (h : ∀ a, 0 < μ.real {a}) : IsFiniteMeasure μ := by
  cases nonempty_fintype α
  refine ⟨?_⟩
  calc μ Set.univ = μ (⋃ a ∈ (Finset.univ : Finset α), {a}) := by simp [Set.iUnion_of_singleton]
    _ ≤ ∑ a, μ {a} := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun a _ => (ENNReal.toReal_pos_iff.mp (h a)).2

/-- On a finite type, positive real atom masses say exactly that the measure is finite
and has full support. -/
theorem isFullSupportMeasure_and_isFiniteMeasure_iff_real_pos [Finite α] :
    IsFullSupportMeasure μ ∧ IsFiniteMeasure μ ↔ ∀ a, 0 < μ.real {a} :=
  ⟨fun ⟨h, _⟩ => isFullSupportMeasure_iff_real_pos.mp h,
    fun h => ⟨.of_real_pos h, isFiniteMeasure_of_real_pos h⟩⟩

/-- A finite measure has full support exactly when its vector of atom masses does. -/
theorem isFullSupportMeasure_iff_isFullSupport [IsFiniteMeasure μ] :
    IsFullSupportMeasure μ ↔ IsFullSupport (fun a => μ.real {a}) :=
  isFullSupportMeasure_iff_real_pos

/-- Under full support an almost-everywhere statement holds at every point. -/
theorem IsFullSupportMeasure.forall_of_ae (h : IsFullSupportMeasure μ) {P : α → Prop}
    (hP : ∀ᵐ a ∂μ, P a) : ∀ a, P a := by
  intro a
  by_contra wrong
  apply h a
  exact measure_mono_null (Set.singleton_subset_iff.mpr wrong) (ae_iff.mp hP)

/-- On a countable type, almost every point is an atom of positive mass. -/
theorem ae_measureReal_singleton_pos [Countable α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂μ, 0 < μ.real {a} := by
  rw [ae_iff, ← Set.biUnion_of_singleton {a | ¬0 < μ.real {a}},
    measure_biUnion_null_iff (Set.to_countable _)]
  intro a ha
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (le_of_not_gt ha) measureReal_nonneg)

/-- A product of finitely many full-support σ-finite measures has full support. -/
theorem IsFullSupportMeasure.pi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {ν : ∀ i, Measure (β i)} [∀ i, SigmaFinite (ν i)] (h : ∀ i, IsFullSupportMeasure (ν i)) :
    IsFullSupportMeasure (Measure.pi ν) := fun u => by
  rw [Measure.pi_singleton]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => h j (u j)

theorem isFullSupportMeasure_toMeasure [Fintype α] [MeasurableSingletonClass α] {p : α → ℝ}
    (hp : IsProbVec p) : IsFullSupportMeasure (toMeasure p hp) ↔ IsFullSupport p := by
  rw [isFullSupportMeasure_iff_real_pos]
  simp only [toMeasure_real_singleton]
  rfl

theorem isFullSupportMeasure_toMeasure_pmf [MeasurableSingletonClass α] (μ : PMF α) :
    IsFullSupportMeasure μ.toMeasure ↔ ∀ a, a ∈ μ.support := by
  refine forall_congr' fun a => ?_
  rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), PMF.mem_support_iff]

end FullSupport

section Couplings

/-- A coupling of two `PMF`s: a law on pairs with marginals `p` and `q`. -/
def IsCouplingPMF (p : PMF α) (q : PMF β) (γ : PMF (α × β)) : Prop :=
  γ.map Prod.fst = p ∧ γ.map Prod.snd = q

/-- A coupling of two measures: a measure on pairs with marginals `μ` and `ν`. -/
def IsCouplingMeasure [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    (J : Measure (α × β)) : Prop :=
  J.map Prod.fst = μ ∧ J.map Prod.snd = ν

variable [Fintype α] [Fintype β]

/-- The table of a coupling of masses summing to one is a probability vector on pairs. -/
theorem IsCoupling.isProbVec_uncurry {p : α → ℝ} {q : β → ℝ} {J : α → β → ℝ}
    (hJ : IsCoupling p q J) (hp : ∑ a, p a = 1) : IsProbVec (fun z : α × β => J z.1 z.2) :=
  ⟨fun z => hJ.nonneg z.1 z.2, by rw [Fintype.sum_prod_type]; simp only [hJ.row, hp]⟩

/-- A `PMF` on pairs couples `p` and `q` exactly when its table of atom masses
couples their vectors of atom masses. -/
theorem isCouplingPMF_iff [DecidableEq α] [DecidableEq β] {p : PMF α} {q : PMF β}
    {γ : PMF (α × β)} :
    IsCouplingPMF p q γ ↔ IsCoupling (ofPMF p) (ofPMF q) (fun a b => ofPMF γ (a, b)) := by
  have rows (a : α) : pushMass Prod.fst (ofPMF γ) a = ∑ b, ofPMF γ (a, b) := by
    rw [pushMass, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
    simp
  have cols (b : β) : pushMass Prod.snd (ofPMF γ) b = ∑ a, ofPMF γ (a, b) := by
    rw [pushMass, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b => ofPMF_nonneg _ _, fun a => ?_, fun b => ?_⟩
    · rw [← rows, ← ofPMF_map, h1]
    · rw [← cols, ← ofPMF_map, h2]
  · rintro ⟨-, hr, hc⟩
    refine ⟨ofPMF_injective ?_, ofPMF_injective ?_⟩
    · funext a; rw [ofPMF_map, rows, hr]
    · funext b; rw [ofPMF_map, cols, hc]

/-- The `PMF` on pairs given by a coupling table of masses summing to one. -/
theorem IsCoupling.isCouplingPMF [DecidableEq α] [DecidableEq β] {p : α → ℝ} {q : β → ℝ}
    {J : α → β → ℝ} (hJ : IsCoupling p q J) (hp : IsProbVec p) (hq : IsProbVec q) :
    IsCouplingPMF (toPMF p hp) (toPMF q hq) (toPMF _ (hJ.isProbVec_uncurry hp.sum_eq_one)) := by
  rw [isCouplingPMF_iff]
  simpa only [ofPMF_toPMF] using hJ

omit [Fintype α] [Fintype β] in
/-- A coupling of `PMF`s gives a coupling of the corresponding measures. -/
theorem IsCouplingPMF.toMeasure [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {p : PMF α} {q : PMF β}
    {γ : PMF (α × β)} (h : IsCouplingPMF p q γ) :
    IsCouplingMeasure p.toMeasure q.toMeasure γ.toMeasure := by
  constructor
  · rw [PMF.toMeasure_map _ _ measurable_fst, h.1]
  · rw [PMF.toMeasure_map _ _ measurable_snd, h.2]

end Couplings

end WeightedMeans.Foundations.Probability
