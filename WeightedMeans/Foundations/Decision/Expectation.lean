module

public import WeightedMeans.Foundations.Probability.Bridges
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Finite expectation, variance and covariance over a weight vector

For weights `w : α → ℝ` on a finite type and a real function `f`:

* `expectation w f = ∑ a, w a * f a`: the expectation of `f`.
* `centered w f a = f a - expectation w f`: `f` minus its mean.
* `variance w f = expectation w (centered w f ^ 2)` and
  `covariance w f g = expectation w (centered w f * centered w g)`.
* `cutVariance p S = p(S) (1 - p(S))`: the variance of the indicator of `S`,
  and `maxCutVariance p`, its largest value over all `S`.

The definitions make sense for any weights; the lemmas carry the
normalisation `∑ w = 1` or the predicate `IsProbVec w` when they use it. For a
probability vector, `expectation` and `variance` are the integral and Mathlib's
`ProbabilityTheory.variance` against `toMeasure w hw`
(`expectation_eq_integral`, `variance_eq_variance`).

`mean P f` is the expectation under a measure on a finite type, read through
its atom masses; `mean_eq_expectation` identifies it with `expectation` and
`mean_eq_integral` with the Bochner integral. -/

@[expose] public section

namespace WeightedMeans.Foundations.Decision

open Finset WeightedMeans.Foundations.Probability MeasureTheory

section Vector

variable {α : Type*} [Fintype α]

/-- The expectation of `f` under the weights `w`: `∑ a, w a * f a`. -/
def expectation (w f : α → ℝ) : ℝ := ∑ a, w a * f a

/-- `f` minus its expectation under `w`. -/
def centered (w f : α → ℝ) (a : α) : ℝ := f a - expectation w f

/-- The variance of `f` under `w`: the expectation of the squared centred function. -/
def variance (w f : α → ℝ) : ℝ := expectation w fun a => centered w f a ^ 2

/-- The covariance of `f` and `g` under `w`. -/
def covariance (w f g : α → ℝ) : ℝ := expectation w fun a => centered w f a * centered w g a

variable {w f g : α → ℝ}

theorem expectation_def (w f : α → ℝ) : expectation w f = ∑ a, w a * f a := rfl

theorem expectation_add (w f g : α → ℝ) :
    expectation w (fun a => f a + g a) = expectation w f + expectation w g := by
  simp [expectation, mul_add, sum_add_distrib]

theorem expectation_sub (w f g : α → ℝ) :
    expectation w (fun a => f a - g a) = expectation w f - expectation w g := by
  simp [expectation, mul_sub, sum_sub_distrib]

theorem expectation_const_mul (w f : α → ℝ) (r : ℝ) :
    expectation w (fun a => r * f a) = r * expectation w f := by
  simp only [expectation, mul_sum, mul_left_comm r]

theorem expectation_mul_const (w f : α → ℝ) (r : ℝ) :
    expectation w (fun a => f a * r) = expectation w f * r := by
  simp only [expectation, sum_mul, mul_assoc]

theorem expectation_sum {ι : Type*} (s : Finset ι) (w : α → ℝ) (f : ι → α → ℝ) :
    expectation w (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectation w (f i) := by
  simp only [expectation, mul_sum]
  exact sum_comm

/-- The expectation of a constant is the constant times the total weight. -/
theorem expectation_const (w : α → ℝ) (c : ℝ) : expectation w (fun _ => c) = c * ∑ a, w a := by
  simp only [expectation, mul_sum, mul_comm]

theorem expectation_const_of_sum (hw : ∑ a, w a = 1) (c : ℝ) : expectation w (fun _ => c) = c := by
  rw [expectation_const, hw, mul_one]

theorem expectation_mono (hw : ∀ a, 0 ≤ w a) (h : ∀ a, f a ≤ g a) : expectation w f ≤ expectation w g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

theorem expectation_nonneg (hw : ∀ a, 0 ≤ w a) (h : ∀ a, 0 ≤ f a) : 0 ≤ expectation w f :=
  sum_nonneg fun a _ => mul_nonneg (hw a) (h a)

/-- Relabelling the type does not change the expectation. -/
theorem expectation_comp_equiv {β : Type*} [Fintype β] (e : β ≃ α) (w f : α → ℝ) :
    expectation (w ∘ e) (f ∘ e) = expectation w f :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-- On a probability vector, the expectation is the integral against `toMeasure`. -/
theorem expectation_eq_integral [MeasurableSpace α] [MeasurableSingletonClass α]
    (hw : IsProbVec w) (f : α → ℝ) : expectation w f = ∫ a, f a ∂toMeasure w hw := by
  rw [integral_fintype (.of_finite)]
  simp only [toMeasure_real_singleton hw, smul_eq_mul, expectation]

theorem expectation_centered (hw : ∑ a, w a = 1) (f : α → ℝ) : expectation w (centered w f) = 0 := by
  change expectation w (fun a => f a - expectation w f) = 0
  rw [expectation_sub, expectation_const_of_sum hw, sub_self]

theorem covariance_comm (w f g : α → ℝ) : covariance w f g = covariance w g f := by
  simp only [covariance, mul_comm]

theorem covariance_self (w f : α → ℝ) : covariance w f f = variance w f := by
  simp only [covariance, variance, sq]

/-- Covariance is the mean of the product minus the product of the means. -/
theorem covariance_eq_sub (hw : ∑ a, w a = 1) (f g : α → ℝ) :
    covariance w f g = expectation w (fun a => f a * g a) - expectation w f * expectation w g := by
  have e (a : α) : centered w f a * centered w g a =
      f a * g a - expectation w g * f a - expectation w f * g a + expectation w f * expectation w g := by
    simp only [centered]; ring
  simp only [covariance, e, expectation_add, expectation_sub, expectation_const_mul, expectation_const_of_sum hw]
  ring

/-- Variance is the mean of the square minus the square of the mean. -/
theorem variance_eq_sub (hw : ∑ a, w a = 1) (f : α → ℝ) :
    variance w f = expectation w (fun a => f a ^ 2) - expectation w f ^ 2 := by
  rw [← covariance_self, covariance_eq_sub hw]
  simp only [sq]

theorem variance_nonneg (hw : ∀ a, 0 ≤ w a) (f : α → ℝ) : 0 ≤ variance w f :=
  expectation_nonneg hw fun _ => sq_nonneg _

/-- The mean squared deviation from any constant `c` is the variance plus the
squared distance from the mean to `c`. -/
theorem expectation_sq_sub (hw : ∑ a, w a = 1) (f : α → ℝ) (c : ℝ) :
    expectation w (fun a => (f a - c) ^ 2) = variance w f + (expectation w f - c) ^ 2 := by
  have e (a : α) : (f a - c) ^ 2 = centered w f a ^ 2 +
      2 * (expectation w f - c) * centered w f a + (expectation w f - c) ^ 2 := by
    simp only [centered]; ring
  simp only [e, expectation_add, expectation_const_mul, expectation_centered hw, expectation_const_of_sum hw]
  rw [variance]; ring

/-- The variance is at most the mean squared deviation from any constant. -/
theorem variance_le_expect_sq_sub (hw : ∑ a, w a = 1) (f : α → ℝ) (c : ℝ) :
    variance w f ≤ expectation w (fun a => (f a - c) ^ 2) := by
  rw [expectation_sq_sub hw]; nlinarith [sq_nonneg (expectation w f - c)]

/-- A function whose values are pairwise within `2 K` has variance at most `K²`
under every probability vector. -/
theorem variance_le_sq_of_spread (hw : IsProbVec w) {K : ℝ}
    (spread : ∀ a b, |f a - f b| ≤ 2 * K) : variance w f ≤ K ^ 2 := by
  have := hw.nonempty
  obtain ⟨lo, -, hl⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨hi, -, hh⟩ := exists_max_image univ f univ_nonempty
  let c := (f lo + f hi) / 2
  have bound (a : α) : (f a - c) ^ 2 ≤ K ^ 2 := by
    have width := (abs_le.mp (spread hi lo)).2
    have low := hl a (mem_univ a)
    have high := hh a (mem_univ a)
    exact sq_le_sq' (by simp only [c]; linarith) (by simp only [c]; linarith)
  calc variance w f ≤ expectation w (fun a => (f a - c) ^ 2) :=
        variance_le_expect_sq_sub hw.sum_eq_one f c
    _ ≤ expectation w (fun _ => K ^ 2) := expectation_mono hw.nonneg bound
    _ = K ^ 2 := expectation_const_of_sum hw.sum_eq_one _

/-- Under a probability vector the variance of `f` is at most half its sum of
squares. Any two values satisfy `(f a - f b)² ≤ 2 (f a² + f b²) ≤ 2 ∑ f²`, so the
spread bound `variance_le_sq_of_spread` applies with `K² = ∑ f² / 2`. Equality holds
for `f = (1, -1)` under the uniform law on two points. -/
theorem variance_le_half_sum_sq (hw : IsProbVec w) (f : α → ℝ) :
    variance w f ≤ (∑ a, f a ^ 2) / 2 := by
  classical
  have hS : 0 ≤ (∑ a, f a ^ 2) / 2 := by positivity
  rw [← Real.sq_sqrt hS]
  apply variance_le_sq_of_spread hw
  intro a b
  by_cases eq : a = b
  · subst b
    simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg ((∑ a, f a ^ 2) / 2))
  have sum : f a ^ 2 + f b ^ 2 ≤ ∑ c, f c ^ 2 := by
    have := sum_le_sum_of_subset_of_nonneg (subset_univ ({a, b} : Finset α))
      (fun c _ _ => sq_nonneg (f c))
    rwa [sum_pair eq] at this
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hS]
  nlinarith [sq_nonneg (f a + f b)]

/-- The Bhatia–Davis bound in expectation form: for values in `[lo, hi]` under a
probability vector, `E f² ≤ (lo + hi) E f - lo hi`, equivalently
`Var f ≤ (hi - E f)(E f - lo)` (Bhatia and Davis,
[2000](https://doi.org/10.2307/2589180)). It is the expectation of the pointwise
inequality `(f - lo)(hi - f) ≥ 0`; equality holds for a law on the two endpoints. -/
theorem expectation_sq_le_of_mem_Icc (hw : IsProbVec w) {lo hi : ℝ}
    (support : ∀ a, f a ∈ Set.Icc lo hi) :
    expectation w (fun a => f a ^ 2) ≤ (lo + hi) * expectation w f - lo * hi := by
  have pt (a : α) : f a ^ 2 ≤ (lo + hi) * f a - lo * hi := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (support a).1) (sub_nonneg.mpr (support a).2)]
  calc expectation w (fun a => f a ^ 2) ≤ expectation w (fun a => (lo + hi) * f a - lo * hi) :=
        expectation_mono hw.nonneg pt
    _ = (lo + hi) * expectation w f - lo * hi := by
        rw [expectation_sub w (fun a => (lo + hi) * f a) (fun _ => lo * hi),
          expectation_const_mul, expectation_const_of_sum hw.sum_eq_one]

/-- Under a probability vector, a function bounded by `V` in absolute value has
expectation bounded by `V`. -/
theorem abs_expectation_le_of_abs_le (hw : IsProbVec w) {V : ℝ} (bound : ∀ a, |f a| ≤ V) :
    |expectation w f| ≤ V := by
  apply abs_le.mpr
  constructor
  · simpa only [expectation_const_of_sum hw.sum_eq_one] using
      expectation_mono (f := fun _ => -V) hw.nonneg (fun a => (abs_le.mp (bound a)).1)
  · simpa only [expectation_const_of_sum hw.sum_eq_one] using
      expectation_mono (g := fun _ => V) hw.nonneg (fun a => (abs_le.mp (bound a)).2)

/-- Under a probability vector, a function whose values are pairwise within `V` stays
within `V` of its mean. -/
theorem abs_centered_le_of_spread (hw : IsProbVec w) {V : ℝ}
    (spread : ∀ a b, |f a - f b| ≤ V) (a : α) : |centered w f a| ≤ V := by
  have low : expectation w (fun _ => f a - V) ≤ expectation w f :=
    expectation_mono hw.nonneg (fun b => by linarith [(abs_le.mp (spread a b)).2])
  have high : expectation w f ≤ expectation w (fun _ => f a + V) :=
    expectation_mono hw.nonneg (fun b => by linarith [(abs_le.mp (spread a b)).1])
  rw [expectation_const_of_sum hw.sum_eq_one] at low high
  exact abs_le.mpr ⟨by unfold centered; linarith, by unfold centered; linarith⟩

/-- The mixed third central moment `E[(f - E f)(g - E g)²]` is at most `V D² / 4` in absolute
value when the values of `f` are pairwise within `V` and those of `g` within `D`. -/
theorem abs_expectation_centered_mul_centered_sq_le (hw : IsProbVec w) {V D : ℝ}
    (spreadf : ∀ a b, |f a - f b| ≤ V) (spreadg : ∀ a b, |g a - g b| ≤ D) :
    |expectation w (fun a => centered w f a * centered w g a ^ 2)| ≤ V * D ^ 2 / 4 := by
  obtain ⟨a₀⟩ := hw.nonempty
  have v0 : 0 ≤ V := by simpa using spreadf a₀ a₀
  have var := variance_le_sq_of_spread (f := g) hw (K := D / 2)
    (fun a b => by linarith [spreadg a b])
  calc
    _ ≤ ∑ a, |w a * (centered w f a * centered w g a ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, w a * (V * centered w g a ^ 2) := by
      apply sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (hw.nonneg a)]
      apply mul_le_mul_of_nonneg_left _ (hw.nonneg a)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (centered w g a))]
      exact mul_le_mul_of_nonneg_right (abs_centered_le_of_spread hw spreadf a) (sq_nonneg _)
    _ = V * variance w g :=
      expectation_const_mul w (fun a => centered w g a ^ 2) V
    _ ≤ V * (D / 2) ^ 2 := mul_le_mul_of_nonneg_left var v0
    _ = V * D ^ 2 / 4 := by ring

/-- On a probability vector, `variance` is Mathlib's variance against `toMeasure`. -/
theorem variance_eq_variance [MeasurableSpace α] [MeasurableSingletonClass α]
    (hw : IsProbVec w) (f : α → ℝ) :
    variance w f = ProbabilityTheory.variance f (toMeasure w hw) := by
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite f).aemeasurable,
    ← expectation_eq_integral hw, ← expectation_eq_integral hw]
  rfl

/-- The variance `p(S) (1 - p(S))` of the indicator of the finite set `S`. -/
def cutVariance (p : α → ℝ) (S : Finset α) : ℝ := (∑ i ∈ S, p i) * (1 - ∑ i ∈ S, p i)

/-- The largest cut variance over all subsets. -/
def maxCutVariance [DecidableEq α] (p : α → ℝ) : ℝ := univ.sup' univ_nonempty (cutVariance p)

/-- Under normalised weights, `cutVariance p S` is the variance of the indicator of `S`. -/
theorem variance_indicator [DecidableEq α] (hp : ∑ a, p a = 1) (S : Finset α) :
    variance p (fun a => if a ∈ S then 1 else 0) = cutVariance p S := by
  rw [variance_eq_sub hp]
  have sq (a : α) : (if a ∈ S then (1 : ℝ) else 0) ^ 2 = if a ∈ S then 1 else 0 := by
    split <;> simp
  have mass : expectation p (fun a => if a ∈ S then 1 else 0) = ∑ i ∈ S, p i := by
    simp [expectation, mul_ite, sum_ite_mem]
  simp only [sq, mass, cutVariance]
  ring

/-- Both universal upper bounds on the cut variance of a probability vector: at
most `1/4`, and at most half of `1 - ∑ p²`. -/
theorem cutVariance_le {p : α → ℝ} (hp : IsProbVec p) (S : Finset α) :
    cutVariance p S ≤ min (1/4) ((1 - ∑ i, p i ^ 2) / 2) := by
  obtain ⟨hp, pm⟩ := hp
  classical
  let s := ∑ i ∈ S, p i
  have rest : ∑ i ∈ Sᶜ, p i = 1 - s := by dsimp [s]; linarith [sum_add_sum_compl S p]
  have h : ∑ i ∈ S, p i ^ 2 ≤ s ^ 2 := sum_sq_le_sq_sum_of_nonneg fun i _ => hp i
  have hc : ∑ i ∈ Sᶜ, p i ^ 2 ≤ (1 - s) ^ 2 :=
    rest ▸ sum_sq_le_sq_sum_of_nonneg fun i _ => hp i
  change s * (1 - s) ≤ _
  apply le_min
  · nlinarith [sq_nonneg (s - 1/2)]
  · nlinarith [sum_add_sum_compl S (fun i => p i ^ 2)]

theorem maxCutVariance_le [DecidableEq α] {p : α → ℝ} (hp : IsProbVec p) :
    maxCutVariance p ≤ min (1/4) ((1 - ∑ i, p i ^ 2) / 2) := by
  obtain ⟨hp, pm⟩ := hp
  exact sup'_le _ _ fun S _ => cutVariance_le ⟨hp, pm⟩ S

end Vector

section Measure

variable {α : Type*} [Fintype α] [MeasurableSpace α]

/-- The expectation of `f` under a measure `P` on a finite type, through the atom
masses `P.real {a}`. -/
def mean (P : Measure α) (f : α → ℝ) : ℝ := ∑ a, P.real {a} * f a

/-- `mean` is `expectation` of the atom masses. -/
theorem mean_eq_expectation (P : Measure α) (f : α → ℝ) :
    mean P f = expectation (fun a => P.real {a}) f := rfl

theorem mean_eq_integral [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P]
    (f : α → ℝ) : mean P f = ∫ a, f a ∂P := by
  simpa [mean, smul_eq_mul] using (integral_fintype (μ := P) (f := f) .of_finite).symm

theorem mean_one [MeasurableSingletonClass α] (P : Measure α) [IsProbabilityMeasure P] :
    mean P (fun _ => 1) = 1 := by
  rw [mean_eq_integral]; simp

/-- For a probability vector, `mean` of `toMeasure` is `expectation`. -/
theorem mean_toMeasure [MeasurableSingletonClass α] {w : α → ℝ} (hw : IsProbVec w)
    (f : α → ℝ) : mean (toMeasure w hw) f = expectation w f := by
  simp [mean, expectation]

section Product

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → Type*} [∀ i, Fintype (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]

/-- For independent coordinates, additive costs average coordinate by coordinate. -/
theorem mean_pi_sum (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (f : ∀ i, E i → ℝ) :
    mean (Measure.pi Q) (fun z => ∑ i, f i (z i)) = ∑ i, mean (Q i) (f i) := by
  classical
  rw [mean_eq_integral, integral_finsetSum _ (fun i _ => Integrable.of_finite)]
  apply Finset.sum_congr rfl
  intro i _
  rw [mean_eq_integral]
  have h := measurePreserving_eval Q i
  rw [← h.map_eq, integral_map h.measurable.aemeasurable
    ((measurable_of_countable _).aestronglyMeasurable)]

end Product

end Measure

end WeightedMeans.Foundations.Decision
