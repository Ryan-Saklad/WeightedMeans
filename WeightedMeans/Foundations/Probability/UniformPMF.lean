module

public import Mathlib.Probability.Distributions.Uniform

/-! # Uniform probability mass functions

`uniformPMFOfFinset s hs` puts mass `1 / |s|` on each point of a nonempty finset `s`
and nothing elsewhere; `uniformPMF α` is the instance `s = univ` on a nonempty finite
type, mass `1 / |α|` at every point. Their measures are Mathlib's
`MeasureTheory.Measure.uniformOfFinset s` (`toMeasure_uniformPMFOfFinset`,
`toMeasure_uniformPMF`), which is a measure rather than a `PMF`. -/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open MeasureTheory
open scoped ENNReal Finset

variable {α : Type*}

section OfFinset

variable {s : Finset α} (hs : s.Nonempty)

/-- The uniform `PMF` on a nonempty finset: mass `1 / |s|` on each point of `s`. -/
noncomputable def uniformPMFOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, if_false]

open scoped Classical in
@[simp]
theorem uniformPMFOfFinset_apply (a : α) :
    uniformPMFOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformPMFOfFinset
  simp only [PMF.ofFinset_apply]

theorem uniformPMFOfFinset_apply_of_mem {a : α} (ha : a ∈ s) :
    uniformPMFOfFinset s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

theorem uniformPMFOfFinset_apply_of_notMem {a : α} (ha : a ∉ s) :
    uniformPMFOfFinset s hs a = 0 := by
  simp [ha]

@[simp]
theorem support_uniformPMFOfFinset : (uniformPMFOfFinset s hs).support = s := by
  ext a
  simp [PMF.mem_support_iff]

theorem mem_support_uniformPMFOfFinset_iff (a : α) :
    a ∈ (uniformPMFOfFinset s hs).support ↔ a ∈ s := by
  simp

open scoped Classical in
theorem toOuterMeasure_uniformPMFOfFinset_apply (t : Set α) :
    (uniformPMFOfFinset s hs).toOuterMeasure t = #{x ∈ s | x ∈ t} / #s := by
  classical
  calc
    (uniformPMFOfFinset s hs).toOuterMeasure t
        = ∑' x, if x ∈ t then uniformPMFOfFinset s hs x else 0 :=
      PMF.toOuterMeasure_apply (uniformPMFOfFinset s hs) t
    _ = ∑' x, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_congr fun x => by simp_rw [uniformPMFOfFinset_apply, ← ite_and, and_comm]
    _ = ∑ x ∈ s with x ∈ t, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_eq_sum fun _ hx => ite_eq_right fun h => hx (Finset.mem_filter.2 h)
    _ = ∑ x ∈ s with x ∈ t, (#s : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∈ s ∧ x ∈ t := by simpa using hx
        simp only [this, and_self_iff, if_true]
    _ = #{x ∈ s | x ∈ t} / #s := by
      simp only [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
theorem toMeasure_uniformPMFOfFinset_apply [MeasurableSpace α] (t : Set α)
    (ht : MeasurableSet t) :
    (uniformPMFOfFinset s hs).toMeasure t = #{x ∈ s | x ∈ t} / #s :=
  (PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ht).trans
    (toOuterMeasure_uniformPMFOfFinset_apply hs t)

/-- The measure of the uniform `PMF` on `s` is Mathlib's uniform measure on `s`. -/
theorem toMeasure_uniformPMFOfFinset [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformPMFOfFinset s hs).toMeasure = Measure.uniformOfFinset s := by
  classical
  have hfin : (uniformPMFOfFinset s hs).toMeasure = ∑ a ∈ s,
      (uniformPMFOfFinset s hs a) • Measure.dirac a := by
    ext t ht
    rw [PMF.toMeasure_apply _ ht, Measure.finsetSum_apply,
      tsum_eq_sum (s := s) (fun x hx => by simp [hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp [Set.indicator_apply, Measure.dirac_apply' _ ht, hx]
  rw [hfin, Measure.uniformOfFinset]
  exact Finset.sum_congr rfl fun a ha => by rw [uniformPMFOfFinset_apply_of_mem hs ha]

end OfFinset

section OfFintype

variable (α) [Fintype α] [Nonempty α]

/-- The uniform `PMF` on a nonempty finite type: mass `1 / |α|` at every point. -/
noncomputable def uniformPMF : PMF α :=
  uniformPMFOfFinset Finset.univ Finset.univ_nonempty

variable {α}

@[simp]
theorem uniformPMF_apply (a : α) : uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniformPMF, Finset.mem_univ, uniformPMFOfFinset_apply]

variable (α) in
@[simp]
theorem support_uniformPMF : (uniformPMF α).support = ⊤ :=
  Set.ext fun x => by simp [PMF.mem_support_iff]

theorem mem_support_uniformPMF (a : α) : a ∈ (uniformPMF α).support := by simp

theorem toOuterMeasure_uniformPMF_apply (s : Set α) [Fintype s] :
    (uniformPMF α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [uniformPMF, toOuterMeasure_uniformPMFOfFinset_apply, Fintype.card_subtype,
    Finset.card_univ]

theorem toMeasure_uniformPMF_apply [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
    [Fintype s] :
    (uniformPMF α).toMeasure s = Fintype.card s / Fintype.card α := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs, toOuterMeasure_uniformPMF_apply]

/-- The measure of the uniform `PMF` on `α` is Mathlib's uniform measure on `univ`. -/
theorem toMeasure_uniformPMF [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformPMF α).toMeasure = Measure.uniformOfFinset Finset.univ :=
  toMeasure_uniformPMFOfFinset _

end OfFintype

end WeightedMeans.Foundations.Probability
