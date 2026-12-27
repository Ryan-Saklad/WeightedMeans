module

public import WeightedMeans.Foundations.Probability.HoeffdingMeasure
public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.ProductMeasureCore
public import WeightedMeans.Foundations.Probability.TotalVariationTests

/-! # Hoeffding's inequality for independent bounded coordinates

For independent real variables `X i` with `X i ∈ [a i, b i]` almost surely,
indexed by a finite set `s`, and `t ≥ 0`,

`P(t ≤ ∑ i ∈ s, (X i - E X i)) ≤ exp(-2 t² / ∑ i ∈ s, (b i - a i)²)`

(`measureReal_sum_sub_integral_ge_le`), with the same bound for the lower tail
and twice it for the two-sided deviation. The ranges may differ between
coordinates and need not be nondegenerate: when every range has length zero the
right side is `exp 0 = 1`. The mean forms (`measureReal_abs_mean_sub_ge_le`)
divide by the number of coordinates with a common range `b - a`, giving
`2 exp(-2 n t² / (b - a)²)`; they need neither `0 < n` nor `a < b`.
`measureReal_exists_abs_mean_sub_ge_le` is the union bound over a finite family
of such systems, which may share randomness.

The finite forms state the same bounds for the product of probability vectors
`tensor p` and a score `f i` on each coordinate, with the event mass in place
of the measure (`eventMass_tensor_sum_sub_expectation_ge_le` and its lower,
two-sided and mean versions). The scores need to lie in their ranges only where
the coordinate law is positive. `eventMass_tensor_exists_abs_mean_sub_ge_le`
adds the union bound over a finite family of scores.

`hoeffdingRadius n δ = √(log (1/δ) / (2n))` is the deviation at which the
one-sided mean bound with unit range equals `δ`.

All statements are about exact real arithmetic and exact independence. -/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory Finset Real
open WeightedMeans.Foundations.Decision (expectation expectation_eq_integral)

noncomputable section


section Finite

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]
  {p : (i : I) → V i → ℝ} {f : (i : I) → V i → ℝ} {a b : I → ℝ} {t : ℝ}

/-- The data the finite forms pass to the measure-level theorems: on the
product of probability vectors, the coordinate scores are independent, have the
coordinate expectations as means, and lie in their ranges almost surely when
they do so on the support of each coordinate law. -/
private theorem tensor_measure_setup (hp : ∀ i, IsProbVec (p i))
    (range : ∀ i x, 0 < p i x → f i x ∈ Set.Icc (a i) (b i)) :
    letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
    ∀ (E : Set ((i : I) → V i)),
      eventMass (tensor p) E = (toMeasure (tensor p) (isProbVec_tensor hp)).real E ∧
      iIndepFun (fun i (r : (i : I) → V i) => f i (r i)) (toMeasure (tensor p) (isProbVec_tensor hp)) ∧
      (∀ i, AEMeasurable (fun r : (i : I) → V i => f i (r i))
        (toMeasure (tensor p) (isProbVec_tensor hp))) ∧
      (∀ i, ∫ r, f i (r i) ∂(toMeasure (tensor p) (isProbVec_tensor hp)) = expectation (p i) (f i)) ∧
      (∀ i, ∀ᵐ r ∂(toMeasure (tensor p) (isProbVec_tensor hp)), f i (r i) ∈ Set.Icc (a i) (b i)) := by
  letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  haveI : ∀ i, MeasurableSingletonClass (V i) := fun _ => ⟨fun _ => trivial⟩
  intro E
  have pi := toMeasure_tensor hp
  have meas (i : I) : Measurable (f i) := measurable_of_finite _
  refine ⟨(toMeasure_real _ E).symm, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [pi]; exact iIndepFun_pi fun i => (meas i).aemeasurable
  · exact ((meas i).comp (measurable_pi_apply i)).aemeasurable
  · rw [pi, integral_comp_eval (meas i).aestronglyMeasurable, expectation_eq_integral (hp i)]
  · rw [ae_iff]
    have zero : (toMeasure (tensor p) (isProbVec_tensor hp)).real
        {r | ¬ f i (r i) ∈ Set.Icc (a i) (b i)} = 0 := by
      rw [toMeasure_real, eventMass_def]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · have hpi : p i (r i) = 0 :=
          le_antisymm (not_lt.mp fun pos => hr (range i (r i) pos)) ((hp i).nonneg (r i))
        exact Finset.prod_eq_zero (Finset.mem_univ i) hpi
      · rfl
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp zero

/-- Hoeffding's inequality on a finite product of probability vectors, upper
tail: scores `f i` with values in `[a i, b i]` on the support of `p i` have a
centered sum at least `t` with mass at most `exp(-2 t² / ∑ (b i - a i)²)`. -/
theorem eventMass_tensor_sum_sub_expectation_ge_le (hp : ∀ i, IsProbVec (p i))
    (range : ∀ i x, 0 < p i x → f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    eventMass (tensor p) {r | t ≤ ∑ i, (f i (r i) - expectation (p i) (f i))} ≤
      exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  obtain ⟨-, ind, meas, mean, ae⟩ := tensor_measure_setup hp range Set.univ
  rw [(tensor_measure_setup hp range _).1]
  have h := measureReal_sum_sub_integral_ge_le (s := univ) ind meas (fun i _ => ae i) ht
  simpa only [mean] using h

/-- Hoeffding's inequality on a finite product of probability vectors, lower tail. -/
theorem eventMass_tensor_sum_sub_expectation_le_neg_le (hp : ∀ i, IsProbVec (p i))
    (range : ∀ i x, 0 < p i x → f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    eventMass (tensor p) {r | ∑ i, (f i (r i) - expectation (p i) (f i)) ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  obtain ⟨-, ind, meas, mean, ae⟩ := tensor_measure_setup hp range Set.univ
  rw [(tensor_measure_setup hp range _).1]
  have h := measureReal_sum_sub_integral_le_neg_le (s := univ) ind meas (fun i _ => ae i) ht
  simpa only [mean] using h

/-- Hoeffding's inequality on a finite product of probability vectors, two-sided. -/
theorem eventMass_tensor_abs_sum_sub_expectation_ge_le (hp : ∀ i, IsProbVec (p i))
    (range : ∀ i x, 0 < p i x → f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    eventMass (tensor p) {r | t ≤ |∑ i, (f i (r i) - expectation (p i) (f i))|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  obtain ⟨-, ind, meas, mean, ae⟩ := tensor_measure_setup hp range Set.univ
  rw [(tensor_measure_setup hp range _).1]
  have h := measureReal_abs_sum_sub_integral_ge_le (s := univ) ind meas (fun i _ => ae i) ht
  simpa only [mean] using h

/-- Two-sided Hoeffding for the empirical mean of scores with a common range on
a finite product of probability vectors: the mean deviates from the mean of the
coordinate expectations by at least `t` with mass at most
`2 exp(-2 n t² / (hi - lo)²)`, where `n` is the number of coordinates. -/
theorem eventMass_tensor_abs_mean_sub_ge_le (hp : ∀ i, IsProbVec (p i)) {lo hi : ℝ}
    (range : ∀ i x, 0 < p i x → f i x ∈ Set.Icc lo hi) (ht : 0 ≤ t) :
    eventMass (tensor p) {r | t ≤ |(∑ i, f i (r i)) / Fintype.card I -
        (∑ i, expectation (p i) (f i)) / Fintype.card I|} ≤
      2 * exp (-2 * Fintype.card I * t ^ 2 / (hi - lo) ^ 2) := by
  letI : ∀ i, MeasurableSpace (V i) := fun _ => ⊤
  obtain ⟨-, ind, meas, mean, ae⟩ :=
    tensor_measure_setup (a := fun _ => lo) (b := fun _ => hi) hp range Set.univ
  rw [(tensor_measure_setup (a := fun _ => lo) (b := fun _ => hi) hp range _).1]
  have h := measureReal_abs_mean_sub_ge_le ind meas ae ht
  simpa only [mean] using h

/-- Two-sided Hoeffding for the empirical mean of one score over iid draws from
a probability vector `w`: `n` draws give a mean at least `t` from
`expectation w g` with mass at most `2 exp(-2 n t² / (hi - lo)²)`. -/
theorem eventMass_iid_abs_mean_sub_ge_le {S : Type*} [Fintype S] {w : S → ℝ} (hw : IsProbVec w)
    {g : S → ℝ} {lo hi : ℝ} (range : ∀ x, 0 < w x → g x ∈ Set.Icc lo hi) (n : ℕ) (ht : 0 ≤ t) :
    eventMass (tensor fun _ : Fin n => w) {r | t ≤ |(∑ i, g (r i)) / n - expectation w g|} ≤
      2 * exp (-2 * n * t ^ 2 / (hi - lo) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc _ ≤ eventMass (tensor fun _ : Fin 0 => w) Set.univ :=
          eventMass_mono (tensor_nonneg _ fun _ => hw.nonneg) (Set.subset_univ _)
      _ = 1 := by rw [eventMass_univ, (isProbVec_tensor fun _ => hw).sum_eq_one]
      _ ≤ _ := by norm_num
  have h := eventMass_tensor_abs_mean_sub_ge_le (I := Fin n) (p := fun _ => w) (f := fun _ => g)
    (fun _ => hw) (fun _ => range) ht
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Fintype.card_fin] at h
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  ext r
  simp [hn']

/-- The union bound over a finite family of score systems: if each
`k : K` has scores `f k i` with values in `[lo, hi]` on the support of `p i`,
some empirical mean deviates by at least `t` from its expectation with mass at
most `2 |K| exp(-2 n t² / (hi - lo)²)`. -/
theorem eventMass_tensor_exists_abs_mean_sub_ge_le {K : Type*} [Fintype K]
    (hp : ∀ i, IsProbVec (p i)) {F : K → (i : I) → V i → ℝ} {lo hi : ℝ}
    (range : ∀ k i x, 0 < p i x → F k i x ∈ Set.Icc lo hi) (ht : 0 ≤ t) :
    eventMass (tensor p) {r | ∃ k, t ≤ |(∑ i, F k i (r i)) / Fintype.card I -
        (∑ i, expectation (p i) (F k i)) / Fintype.card I|} ≤
      2 * Fintype.card K * exp (-2 * Fintype.card I * t ^ 2 / (hi - lo) ^ 2) := by
  have eq : {r : (i : I) → V i | ∃ k, t ≤ |(∑ i, F k i (r i)) / Fintype.card I -
      (∑ i, expectation (p i) (F k i)) / Fintype.card I|} =
      ⋃ k, {r : (i : I) → V i | t ≤ |(∑ i, F k i (r i)) / Fintype.card I -
        (∑ i, expectation (p i) (F k i)) / Fintype.card I|} := by
    ext r; simp
  rw [eq]
  refine (eventMass_iUnion_le (tensor_nonneg _ fun i => (hp i).nonneg) _).trans ?_
  calc _ ≤ ∑ _k : K, 2 * exp (-2 * Fintype.card I * t ^ 2 / (hi - lo) ^ 2) :=
        Finset.sum_le_sum fun k _ => eventMass_tensor_abs_mean_sub_ge_le hp (range k) ht
    _ = _ := by simp [nsmul_eq_mul, mul_assoc, mul_left_comm]

end Finite

section Radius

/-- The Hoeffding radius `√(log (1/δ) / (2n))`: the deviation at which the
one-sided bound `exp(-2 n t²)` for a mean of `n` unit-range coordinates equals
`δ`. -/
def hoeffdingRadius (n : ℕ) (δ : ℝ) : ℝ := √(Real.log (1 / δ) / (2 * n))

theorem hoeffdingRadius_nonneg (n : ℕ) (δ : ℝ) : 0 ≤ hoeffdingRadius n δ := Real.sqrt_nonneg _

/-- At the Hoeffding radius the one-sided unit-range tail is exactly `δ`. -/
theorem exp_neg_two_mul_hoeffdingRadius_sq {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) : exp (-2 * n * hoeffdingRadius n δ ^ 2) = δ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  unfold hoeffdingRadius
  rw [Real.sq_sqrt (div_nonneg hl (by positivity)),
    show -2 * (n : ℝ) * (Real.log (1 / δ) / (2 * n)) = -Real.log (1 / δ) by field_simp,
    Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]

end Radius

end

end WeightedMeans.Foundations.Probability
