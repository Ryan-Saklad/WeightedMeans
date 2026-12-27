module

import WeightedMeans.Foundations.Probability.ProductMeasureCore
public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Foundations.Probability.Bernoulli
public import WeightedMeans.Foundations.Probability.Product
public import WeightedMeans.Statistics.Estimation.WeightingIsEnough
import WeightedMeans.Foundations.Probability.ProductBlocks
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance

@[expose] public section

/-! # Random outcomes: the best weighted sum is within a factor `π / 2` of every method

The unknown numbers `x i` are the means of random outcomes, for example the chances that a system
gives a right answer to question `i`. A random draw shows single outcomes of some of the `i`, and a
linear function of all means is wanted. The best weighted sum of the seen outcomes is still within a
factor `π / 2` of every method.

The error of a weighting depends only on the means `x` and the second moments `s` of the outcomes.
It is a matrix form in its weights. Its matrix is the covariance matrix of the means together with
noisy copies, one for every seen outcome (`noisyCovariance`). So the minimax theorem again gives a
least favourable pair `(M, s)`. Against every method we use a normal vector `g` with the covariance
matrix `M`. An outcome of `i` has the size `√(s i)` and the sign of `g i` plus its own normal noise
with variance `s i - M i i`. For given `g` the outcomes are independent, and their means have
`√(2 / π)` times the covariances of `g`.

* `outcomeError_weighting`: the error of a weighting depends on means and second moments only.
* `integral_noisySign_pi`: for given numbers the seen outcomes are independent.
* `two_div_pi_mul_linearResidual_noisy_le`: the floor for one draw.
* `exists_weights_of_second_moments_le`: some weights are within a factor `π / 2` of every method,
  for all laws with bounded second moments.
* `exists_weights_of_outcomes_abs_le`: the same for outcomes with known bounds. The laws that are
  hard for a method have two values only.
* `weightingWithinHalfPiOutcomes`: the theorem for second moments in a convex and compact set.

Fixed numbers and random outcomes are compared at the end of the file.

* `outcomeError_dirac`: fixed numbers are the special case of outcomes with one value only.
* `outcomeError_comp_of_injective`: a method that uses only a part of the outcomes has the error
  that it has if only this part is drawn.
* `outcomeError_le_of_samplingError_le`: a method that is good for all fixed numbers is nearly as
  good for random outcomes, if every number has a small part in the wanted combination.
* `outcomeError_of_signs`: for outcomes `1` and `-1` the error of any method is a finite sum.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w

noncomputable section

section Moments

variable {ι Λ : Type*} [Fintype ι] {D : Set (ι → ℝ)}

/-- Covariance matrices `M` and second moments `s` that fit together: `s` lies in `D`, and the
variances `M i i` are at most `s i`. -/
def momentsIn (D : Set (ι → ℝ)) : Set (Matrix ι ι ℝ × (ι → ℝ)) :=
  {m | m.1.PosSemidef ∧ m.2 ∈ D ∧ ∀ i, m.1 i i ≤ m.2 i}

omit [Fintype ι] in
theorem convex_momentsIn (hD : Convex ℝ D) : Convex ℝ (momentsIn D) := by
  rintro ⟨M, s⟩ ⟨hM, hs, le⟩ ⟨N, t⟩ ⟨hN, ht, le'⟩ a c ha hc h
  refine ⟨(hM.smul ha).add (hN.smul hc), hD hs ht ha hc h, fun i => ?_⟩
  change a * M i i + c * N i i ≤ a * s i + c * t i
  exact add_le_add (mul_le_mul_of_nonneg_left (le i) ha) (mul_le_mul_of_nonneg_left (le' i) hc)

theorem isCompact_momentsIn (hD : IsCompact D) : IsCompact (momentsIn D) := by
  obtain ⟨B, hB⟩ := hD.isBounded.exists_norm_le
  have box : IsCompact {M : Matrix ι ι ℝ | ∀ i, i ∈ Set.univ → ∀ j, j ∈ Set.univ →
      M i j ∈ Set.Icc (-B) B} :=
    isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι => isCompact_Icc
  have closed : IsClosed {m : Matrix ι ι ℝ × (ι → ℝ) | ∀ i, m.1 i i ≤ m.2 i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  refine (box.prod hD).of_isClosed_subset ((isClosed_setOfPred_posSemidef.preimage
    continuous_fst).inter ((hD.isClosed.preimage continuous_snd).inter closed)) ?_
  rintro ⟨M, s⟩ ⟨hM, hs, le⟩
  refine ⟨fun i _ j _ => ?_, hs⟩
  have diag (k : ι) : M k k ≤ B :=
    (le k).trans ((le_abs_self _).trans ((norm_le_pi_norm s k).trans (hB _ hs)))
  have := abs_le.1 ((abs_entry_le hM i j).trans (by linarith [diag i, diag j] : _ ≤ B))
  exact ⟨this.1, this.2⟩

variable [DecidableEq ι] [DecidableEq Λ]

/-- The covariance matrix of the numbers `g i` together with noisy copies `g (J l) + z l`. The
numbers have the covariance matrix `M`. The noise is independent, and `z l` has the variance
`s (J l) - M (J l) (J l)`. So the copy has the variance `s (J l)`. -/
def noisyCovariance (J : Λ → ι) (m : Matrix ι ι ℝ × (ι → ℝ)) : Matrix (ι ⊕ Λ) (ι ⊕ Λ) ℝ :=
  m.1.submatrix (Sum.elim id J) (Sum.elim id J) +
    diagonal (Sum.elim 0 fun l => m.2 (J l) - m.1 (J l) (J l))

omit [Fintype ι] in
theorem posSemidef_noisyCovariance (J : Λ → ι) {m : Matrix ι ι ℝ × (ι → ℝ)} (hm : m ∈ momentsIn D)
    [Finite Λ] : (noisyCovariance J m).PosSemidef := by
  refine (hm.1.submatrix _).add (PosSemidef.diagonal fun k => ?_)
  rcases k with i | l
  · exact le_rfl
  · exact sub_nonneg.2 (hm.2.2 (J l))

omit [Fintype ι] in
theorem isLinearMap_noisyCovariance (J : Λ → ι) : IsLinearMap ℝ (noisyCovariance J) where
  map_add m n := by
    ext k l
    rcases k with i | k <;> rcases l with j | l <;> simp [noisyCovariance, diagonal_apply]
    by_cases h : k = l <;> simp [h]
  map_smul a m := by
    ext k l
    rcases k with i | k <;> rcases l with j | l <;> simp [noisyCovariance, diagonal_apply]
    by_cases h : k = l <;> simp [h]

omit [Fintype ι] in
theorem continuous_noisyCovariance (J : Λ → ι) : Continuous (noisyCovariance J) := by
  unfold noisyCovariance
  refine (Continuous.matrix_submatrix continuous_fst _ _).add (Continuous.matrix_diagonal ?_)
  refine continuous_pi fun k => ?_
  rcases k with i | l
  · exact continuous_const
  · simp only [Sum.elim_inr]
    fun_prop

/-- The matrix form of fixed means `x` and second moments `s`. -/
theorem form_noisyCovariance [Fintype Λ] (J : Λ → ι) (x s : ι → ℝ) (u : ι ⊕ Λ → ℝ) :
    u ⬝ᵥ noisyCovariance J (vecMulVec x x, s) *ᵥ u =
      (∑ i, u (.inl i) * x i + ∑ l, u (.inr l) * x (J l)) ^ 2 +
        ∑ l, u (.inr l) ^ 2 * (s (J l) - x (J l) ^ 2) := by
  have same : (vecMulVec x x).submatrix (Sum.elim id J) (Sum.elim id J) =
      vecMulVec (x ∘ Sum.elim id J) (x ∘ Sum.elim id J) := rfl
  rw [noisyCovariance, add_mulVec, dotProduct_add, same, vecMulVec_mulVec, dotProduct_smul]
  congr 1
  · rw [dotProduct_comm u]
    simp only [dotProduct, Function.comp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      id_eq, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm (x _)]
    ring
  · simp only [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Pi.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Sum.elim_inr, vecMulVec_apply]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The form grows with the second moments. -/
theorem form_noisyCovariance_mono [Fintype Λ] (J : Λ → ι) (x : ι → ℝ) {s t : ι → ℝ}
    (h : ∀ i, s i ≤ t i) (u : ι ⊕ Λ → ℝ) :
    u ⬝ᵥ noisyCovariance J (vecMulVec x x, s) *ᵥ u ≤
      u ⬝ᵥ noisyCovariance J (vecMulVec x x, t) *ᵥ u := by
  rw [form_noisyCovariance, form_noisyCovariance]
  gcongr with l _
  exact h _

end Moments

section Weightings

/-- The squared error of a sum of independent real scores equals squared bias
plus the sum of the individual variances. The inputs may be vector valued. -/
theorem integral_sq_sum_apply_sub {S X : Type*} [Fintype S] [MeasurableSpace X] {P : S → Measure X}
    [∀ l, IsProbabilityMeasure (P l)] {F : S → X → ℝ} (h : ∀ l, MemLp (F l) 2 (P l)) (c : ℝ) :
    ∫ y, (∑ l, F l (y l) - c) ^ 2 ∂Measure.pi P = (∑ l, ∫ t, F l t ∂P l - c) ^ 2 +
      ∑ l, Var[F l; P l] := by
  have one (l : S) : MemLp (fun y : S → X => F l (y l)) 2 (Measure.pi P) :=
    (h l).comp_measurePreserving (measurePreserving_eval P l)
  have sum : MemLp (fun y : S → X => ∑ l, F l (y l)) 2 (Measure.pi P) :=
    memLp_finsetSum _ fun l _ => one l
  have mean : ∫ y, ∑ l, F l (y l) ∂Measure.pi P = ∑ l, ∫ t, F l t ∂P l := by
    rw [integral_finsetSum _ fun l _ => (one l).integrable one_le_two]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact integral_comp_eval (h l).aestronglyMeasurable
  have var : Var[fun y : S → X => ∑ l, F l (y l); Measure.pi P] = ∑ l, Var[F l; P l] := by
    have := variance_sum_pi (μ := P) (X := F) h
    have same : (∑ l, fun y : S → X => F l (y l)) = fun y => ∑ l, F l (y l) := by
      ext y
      simp
    rwa [same] at this
  have centred := variance_eq_sub (X := fun y : S → X => ∑ l, F l (y l) - c)
    (sum.sub (memLp_const c))
  have first : ∫ y : S → X, (∑ l, F l (y l) - c) ∂Measure.pi P = ∑ l, ∫ t, F l t ∂P l - c := by
    rw [integral_sub (sum.integrable one_le_two) (integrable_const c), mean]
    simp
  rw [variance_sub_const sum.aestronglyMeasurable c, var, first] at centred
  simp only [Pi.pow_apply] at centred
  linarith

/-- The mean squared distance of a weighted sum of independent outcomes from a number `c`: the
squared distance of its mean from `c` plus its variance. -/
theorem integral_sq_sum_mul_sub {S : Type*} [Fintype S] {P : S → Measure ℝ}
    [∀ l, IsProbabilityMeasure (P l)] (h : ∀ l, MemLp (fun t => t) 2 (P l)) (w : S → ℝ) (c : ℝ) :
    ∫ y, (∑ l, w l * y l - c) ^ 2 ∂Measure.pi P = (∑ l, w l * ∫ t, t ∂P l - c) ^ 2 +
      ∑ l, w l ^ 2 * (∫ t, t ^ 2 ∂P l - (∫ t, t ∂P l) ^ 2) := by
  refine (integral_sq_sum_apply_sub (F := fun l t => w l * t)
    (fun l => (h l).const_mul (w l)) c).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (fun a : ℝ => (a - c) ^ 2) (Finset.sum_congr rfl fun l _ =>
      integral_const_mul (μ := P l) (w l) (fun t => t))
  · refine Finset.sum_congr rfl fun l _ => ?_
    exact (variance_const_mul (w l) (fun t => t) (P l)).trans
      (congrArg (w l ^ 2 * ·) (variance_eq_sub (h l)))

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]

/-- The places of draw `ω` among all places of all draws, behind the numbers themselves. -/
def seenPlaces (ι : Type v) (S : Ω → Type w) [∀ ω, Fintype (S ω)] (ω : Ω) :
    Finset (ι ⊕ Σ ω, S ω) :=
  Finset.univ.map ⟨fun l : S ω => .inr ⟨ω, l⟩, fun l l' h => by simpa using h⟩

omit [Fintype Ω] [Fintype ι] in
theorem inr_mem_seenPlaces {ω ω' : Ω} {l : S ω'} :
    (.inr ⟨ω', l⟩ : ι ⊕ Σ ω, S ω) ∈ seenPlaces ι S ω ↔ ω' = ω := by
  constructor
  · intro h
    obtain ⟨l', -, same⟩ := Finset.mem_map.1 h
    have := Sum.inr.inj same
    exact (congrArg Sigma.fst this).symm
  · rintro rfl
    exact Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩

omit [Fintype Ω] [Fintype ι] in
theorem inl_notMem_seenPlaces {ω : Ω} {i : ι} : (.inl i : ι ⊕ Σ ω, S ω) ∉ seenPlaces ι S ω := by
  simp [seenPlaces]

variable [DecidableEq ι] [DecidableEq (Σ ω, S ω)]

/-- **The error of a weighting depends on means and second moments only.** It is the matrix form of
the weights at the covariance matrix that belongs to the means and the second moments. -/
theorem outcomeError_weighting (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (W : Ω → (ι ⊕ Σ ω, S ω) → ℝ) {P : ι → Measure ℝ} (hP : ∀ i, IsProbabilityMeasure (P i))
    (sq : ∀ i, Integrable (fun t => t ^ 2) (P i)) :
    outcomeError p J b (weighting fun ω l => W ω (.inr ⟨ω, l⟩)) P =
      weightingForm p (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0) W
        (noisyCovariance (fun l : Σ ω, S ω => J l.1 l.2)
          (vecMulVec (fun i => ∫ t, t ∂P i) (fun i => ∫ t, t ∂P i), fun i => ∫ t, t ^ 2 ∂P i)) := by
  classical
  refine Finset.sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  have mem (l : S ω) : MemLp (fun t => t) 2 (P (J ω l)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (sq _)
  let u : (ι ⊕ Σ ω, S ω) → ℝ :=
    (seenPlaces ι S ω : Set (ι ⊕ Σ ω, S ω)).indicator (W ω) - Sum.elim (b ω) 0
  have left (i : ι) : u (.inl i) = -b ω i := by
    simp [u, inl_notMem_seenPlaces]
  have right (ω' : Ω) (l : S ω') :
      u (.inr ⟨ω', l⟩) = if ω' = ω then W ω (.inr ⟨ω', l⟩) else 0 := by
    simp [u, Set.indicator_apply, inr_mem_seenPlaces]
  refine (integral_sq_sum_mul_sub mem _ _).trans (Eq.trans ?_ (form_noisyCovariance _ _ _ u).symm)
  simp only [left, Fintype.sum_sigma, right]
  rw [Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp),
    Finset.sum_eq_single ω (fun ω' _ h => by simp [h]) (by simp)]
  simp only [ite_eq_left, neg_mul, Finset.sum_neg_distrib]
  congr 2
  ring

end Weightings

section Laws

/-- A function on the values of `φ` needs no measurability if `φ` has finitely many values. -/
theorem aestronglyMeasurable_map_of_finite_range {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} [MeasurableSingletonClass β] {μ : Measure α} {φ : α → β}
    (hφ : Measurable φ) (fin : (Set.range φ).Finite) (F : β → ℝ) :
    AEStronglyMeasurable F (μ.map φ) := by
  classical
  refine ⟨(Set.range φ).indicator F, Measurable.stronglyMeasurable ?_, ?_⟩
  · refine (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne ?_
    refine fin.countable.mono fun x hx => ?_
    by_contra h
    simp [h] at hx
  · have null : μ.map φ (Set.range φ)ᶜ = 0 := by
      rw [Measure.map_apply hφ fin.measurableSet.compl]
      simp
    have sub : {x | ¬F x = (Set.range φ).indicator F x} ⊆ (Set.range φ)ᶜ :=
      fun x hx h => hx (Set.indicator_of_mem h F).symm
    exact ae_iff.2 (measure_mono_null sub null)

variable {ι : Type*} {m : Matrix ι ι ℝ × (ι → ℝ)}

/-- The law of the noise for the number `i`: normal with mean zero and variance `s i - M i i`. -/
def noise (m : Matrix ι ι ℝ × (ι → ℝ)) (i : ι) : Measure ℝ :=
  gaussianReal 0 (m.2 i - m.1 i i).toNNReal

instance isProbabilityMeasure_noise (i : ι) : IsProbabilityMeasure (noise m i) := by
  unfold noise
  infer_instance

/-- The outcome `√(s i)` or `-√(s i)` with the sign of `g i + t`. The sign of zero counts as `1`. -/
def noisySign (m : Matrix ι ι ℝ × (ι → ℝ)) (g : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  √(m.2 i) * if 0 ≤ g i + t then 1 else -1

/-- The law of the outcomes of `i` for given numbers `g`. The outcome has the size `√(s i)` and the
sign of `g i` plus noise. -/
def signLaw (m : Matrix ι ι ℝ × (ι → ℝ)) (g : ι → ℝ) (i : ι) : Measure ℝ :=
  (noise m i).map (noisySign m g i)

theorem measurable_noisySign (g : ι → ℝ) (i : ι) : Measurable (noisySign m g i) := by
  unfold noisySign
  exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const)

theorem noisySign_sq {i : ι} (h : 0 ≤ m.2 i) (g : ι → ℝ) (t : ℝ) :
    noisySign m g i t ^ 2 = m.2 i := by
  unfold noisySign
  split_ifs <;> simp [sq_sqrt h]

theorem abs_noisySign (g : ι → ℝ) (i : ι) (t : ℝ) : |noisySign m g i t| = √(m.2 i) := by
  unfold noisySign
  split_ifs <;> simp [abs_of_nonneg (sqrt_nonneg _)]

instance isProbabilityMeasure_signLaw (g : ι → ℝ) (i : ι) :
    IsProbabilityMeasure (signLaw m g i) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_noisySign g i).aemeasurable).2 inferInstance

/-- An outcome has two values only. -/
theorem signLaw_pair (g : ι → ℝ) (i : ι) : signLaw m g i {√(m.2 i), -√(m.2 i)} = 1 := by
  rw [signLaw, Measure.map_apply (measurable_noisySign g i) (Set.toFinite _).measurableSet]
  have : noisySign m g i ⁻¹' {√(m.2 i), -√(m.2 i)} = Set.univ := by
    ext t
    unfold noisySign
    by_cases h : 0 ≤ g i + t <;> simp [h]
  rw [this, measure_univ]

theorem integral_signLaw (g : ι → ℝ) (i : ι) :
    ∫ t, t ∂signLaw m g i = ∫ t, noisySign m g i t ∂noise m i :=
  integral_map (measurable_noisySign g i).aemeasurable aestronglyMeasurable_id

theorem signLaw_mem {D : Set (ι → ℝ)} (hm : m ∈ momentsIn D) (g : ι → ℝ) :
    signLaw m g ∈ outcomeLaws D := by
  have nonneg (i : ι) : 0 ≤ m.2 i := hm.1.diag_nonneg.trans (hm.2.2 i)
  have meas (i : ι) := (measurable_noisySign (m := m) g i).aemeasurable (μ := noise m i)
  refine ⟨fun i => ⟨inferInstance, ?_⟩, ?_⟩
  · rw [signLaw, integrable_map_measure (by fun_prop) (meas i)]
    simp only [Function.comp_def, noisySign_sq (nonneg i)]
    exact integrable_const _
  · have (i : ι) : ∫ t, t ^ 2 ∂signLaw m g i = m.2 i := by
      rw [signLaw, integral_map (meas i) (by fun_prop)]
      simp [noisySign_sq (nonneg i)]
    simp only [this]
    exact hm.2.1

/-- **Given the numbers, the seen outcomes are independent.** The place `l` shows an outcome of
`J (e l)` with the law `signLaw m g (J (e l))`. -/
theorem integral_noisySign_pi {Λ S : Type*} [Fintype Λ] [Fintype S] (J : Λ → ι) (g : ι → ℝ)
    {e : S → Λ} (he : Function.Injective e) (F : (S → ℝ) → ℝ) :
    ∫ z, F (fun l => noisySign m g (J (e l)) (z (e l))) ∂Measure.pi (fun l => noise m (J l)) =
      ∫ y, F y ∂Measure.pi fun l => signLaw m g (J (e l)) := by
  have meas (l : S) : Measurable fun z : Λ → ℝ => noisySign m g (J (e l)) (z (e l)) :=
    (measurable_noisySign g _).comp (measurable_pi_apply _)
  have law : (Measure.pi fun l => noise m (J l)).map
      (fun z l => noisySign m g (J (e l)) (z (e l))) =
        Measure.pi fun l => signLaw m g (J (e l)) := by
    have ind : iIndepFun (fun (l : Λ) (z : Λ → ℝ) => noisySign m g (J l) (z l))
        (Measure.pi fun l => noise m (J l)) :=
      iIndepFun_pi fun l => (measurable_noisySign g (J l)).aemeasurable
    rw [(ind.precomp he).map_fun_eq_pi_map fun l => (meas l).aemeasurable]
    congr 1
    funext l
    have := Measure.map_map (μ := Measure.pi fun l => noise m (J l))
      (measurable_noisySign (m := m) g (J (e l))) (measurable_pi_apply (e l))
    have eval : (Measure.pi fun l => noise m (J l)).map (fun z => z (e l)) = noise m (J (e l)) :=
      (measurePreserving_eval _ (e l)).map_eq
    rw [eval] at this
    exact this.symm
  have fin : (Set.range fun (z : Λ → ℝ) l => noisySign m g (J (e l)) (z (e l))).Finite := by
    refine (Set.finite_range fun (σ : S → Bool) l =>
      √(m.2 (J (e l))) * if σ l then (1 : ℝ) else -1).subset ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨fun l => decide (0 ≤ g (J (e l)) + z (e l)), by simp [noisySign]⟩
  have all := Measurable.of_eval meas
  rw [← law, integral_map all.aemeasurable (aestronglyMeasurable_map_of_finite_range all fin F)]

end Laws

section Draw

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] {m : Matrix ι ι ℝ × (ι → ℝ)}

/-- The joint law of a normal vector `g` with the covariance matrix `M` and of independent noise,
one piece for every place `l`. -/
def hidden (m : Matrix ι ι ℝ × (ι → ℝ)) (J : Λ → ι) : Measure (EuclideanSpace ℝ ι × (Λ → ℝ)) :=
  (multivariateGaussian 0 m.1).prod (Measure.pi fun l => noise m (J l))

instance isProbabilityMeasure_hidden (J : Λ → ι) : IsProbabilityMeasure (hidden m J) := by
  unfold hidden
  infer_instance

/-- The noise in the variable `k`: none for the numbers themselves. -/
def noisePart (k : ι ⊕ Λ) (z : EuclideanSpace ℝ ι × (Λ → ℝ)) : ℝ :=
  Sum.elim (fun _ => 0) (fun l => z.2 l) k

/-- The numbers `g i` themselves and their noisy copies `g (J l) + z l`. -/
def copies (J : Λ → ι) (k : ι ⊕ Λ) (z : EuclideanSpace ℝ ι × (Λ → ℝ)) : ℝ :=
  z.1 (Sum.elim id J k) + noisePart k z

theorem hasGaussianLaw_copies (J : Λ → ι) :
    HasGaussianLaw (fun z k => copies J k z) (hidden m J) := by
  have : IsGaussian (Measure.pi fun l => noise m (J l)) := by
    have one (l : Λ) :
        HasGaussianLaw (fun z : Λ → ℝ => z l) (Measure.pi fun l => noise m (J l)) := by
      have eval : (Measure.pi fun l => noise m (J l)).map (fun z => z l) = noise m (J l) :=
        (measurePreserving_eval _ l).map_eq
      have normal : IsGaussian (noise m (J l)) := by
        unfold noise
        infer_instance
      exact { isGaussian_map := eval ▸ normal
              aemeasurable := (measurable_pi_apply l).aemeasurable }
    have := (iIndepFun.hasGaussianLaw one
      (iIndepFun_pi (X := fun _ => id) fun l => aemeasurable_id)).isGaussian_map
    have same : (fun (z : Λ → ℝ) l => z l) = id := rfl
    rwa [same, Measure.map_id] at this
  have : IsGaussian (hidden m J) := by
    unfold hidden
    infer_instance
  have := (IsGaussian.hasGaussianLaw_id (μ := hidden m J)).map_fun
    (ContinuousLinearMap.pi fun k : ι ⊕ Λ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (Sum.elim id J k)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) (Λ → ℝ)) +
        (Sum.elim (fun _ => 0) (fun l => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ => ℝ) l)
          k).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) (Λ → ℝ)))
  convert this using 2
  ext k
  rcases k with i | l <;> simp [copies, noisePart]

theorem memLp_number (J : Λ → ι) (i : ι) :
    MemLp (fun z : EuclideanSpace ℝ ι × (Λ → ℝ) => z.1 i) 2 (hidden m J) :=
  ((hasGaussianLaw_coordinates m.1).eval i).memLp_two.comp_fst _

omit [Fintype ι] [DecidableEq ι] [Fintype Λ] in
theorem memLp_noise (i : ι) : MemLp (fun t => t) 2 (noise m i) :=
  memLp_id_gaussianReal 2

theorem memLp_noisePart (J : Λ → ι) (k : ι ⊕ Λ) : MemLp (noisePart k) 2 (hidden m J) := by
  rcases k with i | l
  · exact memLp_const 0
  · exact ((memLp_noise (J l)).comp_measurePreserving
      (measurePreserving_eval (fun l => noise m (J l)) l)).comp_snd _

theorem integral_copies (J : Λ → ι) (k : ι ⊕ Λ) : ∫ z, copies J k z ∂hidden m J = 0 := by
  unfold copies
  rw [integral_add ((memLp_number J _).integrable one_le_two)
    ((memLp_noisePart J k).integrable one_le_two)]
  have first (i : ι) : ∫ z : EuclideanSpace ℝ ι × (Λ → ℝ), z.1 i ∂hidden m J = 0 := by
    unfold hidden
    rw [integral_fun_fst fun g : EuclideanSpace ℝ ι => g i, integral_coordinate, smul_zero]
  have second : ∫ z, noisePart k z ∂hidden m J = 0 := by
    rcases k with i | l
    · simp [noisePart]
    · have : ∫ y : Λ → ℝ, y l ∂Measure.pi (fun l => noise m (J l)) = 0 := by
        rw [integral_eval]
        exact integral_id_gaussianReal
      unfold hidden
      simp only [noisePart, Sum.elim_inr]
      rw [integral_fun_snd fun y : Λ → ℝ => y l, this, smul_zero]
  rw [first, second, add_zero]

/-- The numbers and their noisy copies have the covariance matrix `noisyCovariance`. -/
theorem covariance_copies [DecidableEq Λ] (hM : m.1.PosSemidef) (le : ∀ i, m.1 i i ≤ m.2 i)
    (J : Λ → ι) (k l : ι ⊕ Λ) :
    cov[copies J k, copies J l; hidden m J] = noisyCovariance J m k l := by
  have numbers (i j : ι) : cov[fun z : EuclideanSpace ℝ ι × (Λ → ℝ) => z.1 i,
      fun z => z.1 j; hidden m J] = m.1 i j := by
    have map : (hidden m J).map Prod.fst = multivariateGaussian 0 m.1 :=
      measurePreserving_fst.map_eq
    rw [← covariance_eval_multivariateGaussian (μ := 0) hM i j, ← map]
    exact (covariance_map_fun (X := fun g : EuclideanSpace ℝ ι => g i) (Y := fun g => g j)
      (by fun_prop) (by fun_prop) (by fun_prop)).symm
  have mixed (i : ι) (k : ι ⊕ Λ) : cov[fun z : EuclideanSpace ℝ ι × (Λ → ℝ) => z.1 i,
      noisePart k; hidden m J] = 0 := by
    rcases k with j | l
    · exact covariance_const_right 0
    · exact covariance_fst_snd_prod ((hasGaussianLaw_coordinates m.1).eval i).memLp_two
        ((memLp_noise (J l)).comp_measurePreserving
          (measurePreserving_eval (fun l => noise m (J l)) l))
  have noises : cov[noisePart k, noisePart l; hidden m J] =
      diagonal (Sum.elim 0 fun l => m.2 (J l) - m.1 (J l) (J l)) k l := by
    rcases k with i | k
    · refine (covariance_const_left 0).trans ?_
      rcases l with j | l <;> simp [diagonal_apply]
    rcases l with j | l
    · refine (covariance_const_right 0).trans ?_
      simp
    have mem (l : Λ) : MemLp (fun y : Λ → ℝ => y l) 2 (Measure.pi fun l => noise m (J l)) :=
      (memLp_noise (J l)).comp_measurePreserving (measurePreserving_eval _ l)
    have map : (hidden m J).map Prod.snd = Measure.pi fun l => noise m (J l) :=
      measurePreserving_snd.map_eq
    have down : cov[noisePart (ι := ι) (.inr k), noisePart (.inr l); hidden m J] =
        cov[fun y : Λ → ℝ => y k, fun y => y l; Measure.pi fun l => noise m (J l)] := by
      rw [← map]
      exact (covariance_map_fun (measurable_pi_apply k).aestronglyMeasurable
        (measurable_pi_apply l).aestronglyMeasurable measurable_snd.aemeasurable).symm
    rw [down]
    by_cases h : k = l
    · subst h
      rw [covariance_self (mem k).aemeasurable,
        (measurePreserving_eval (fun l => noise m (J l)) k).variance_fun_comp
          (f := fun t : ℝ => t) (by fun_prop)]
      unfold noise
      rw [variance_fun_id_gaussianReal, coe_toNNReal _ (sub_nonneg.2 (le _))]
      simp
    · have ind := (iIndepFun_pi (μ := fun l => noise m (J l)) (X := fun _ => id)
        fun l => aemeasurable_id).indepFun h
      rw [diagonal_apply_ne _ (by simpa using h)]
      exact ind.covariance_eq_zero (mem k) (mem l)
  have split (k : ι ⊕ Λ) : copies J k =
      (fun z : EuclideanSpace ℝ ι × (Λ → ℝ) => z.1 (Sum.elim id J k)) + noisePart k := rfl
  have memN := memLp_number (m := m) J
  have memP := memLp_noisePart (m := m) J
  rw [split k, split l, covariance_add_left (memN _) (memP _) ((memN _).add (memP _)),
    covariance_add_right (memN _) (memN _) (memP _),
    covariance_add_right (memP _) (memN _) (memP _), numbers, mixed, covariance_comm (noisePart k),
    mixed, noises, noisyCovariance]
  simp

/-- The mean of the outcomes of `i` is a bounded and measurable function of the numbers. -/
theorem memLp_mean_signLaw (i : ι) :
    MemLp (fun g : EuclideanSpace ℝ ι => ∫ t, t ∂signLaw m g i) 2 (multivariateGaussian 0 m.1) := by
  simp only [integral_signLaw]
  have meas : Measurable fun z : EuclideanSpace ℝ ι × ℝ => noisySign m z.1 i z.2 := by
    unfold noisySign
    exact measurable_const.mul (Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const)
  refine .of_bound meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (√(m.2 i))
    (.of_forall fun g => ?_)
  have := norm_integral_le_of_norm_le_const (μ := noise m i) (f := noisySign m g i)
    (.of_forall fun t => (abs_noisySign (m := m) g i t).le)
  simpa using this

/-- The means of the outcomes have `√(2 / π)` times the covariances of the numbers. -/
theorem integral_mean_signLaw_mul (hM : m.1.PosSemidef) (le : ∀ i, m.1 i i ≤ m.2 i) (i j : ι) :
    ∫ g : EuclideanSpace ℝ ι, (∫ t, t ∂signLaw m g i) * g j ∂multivariateGaussian 0 m.1 =
      √(2 / π) * m.1 i j := by
  have nonneg : 0 ≤ m.2 i := hM.diag_nonneg.trans (le i)
  let J : Unit → ι := fun _ => i
  have law := hasGaussianLaw_copies (m := m) J
  have key := sqrt_variance_mul_integral_sign_mul (law.prodMk (.inr ()) (.inl j))
    (integral_copies J _) (integral_copies J _)
  have var : Var[copies J (.inr ()); hidden m J] = m.2 i := by
    rw [← covariance_self (law.eval (.inr ())).aemeasurable]
    refine (covariance_copies hM le J _ _).trans ?_
    simp [noisyCovariance, J]
  have cov : cov[copies J (.inr ()), copies J (.inl j); hidden m J] = m.1 i j := by
    refine (covariance_copies hM le J _ _).trans ?_
    simp [noisyCovariance, J]
  have var' : Var[fun z => copies J (.inr ()) z; hidden m J] = m.2 i := var
  have cov' : cov[fun z => copies J (.inr ()) z, fun z => copies J (.inl j) z; hidden m J] =
      m.1 i j := cov
  rw [var', cov', ← integral_const_mul] at key
  rw [← key]
  have signs : MemLp (fun z => noisySign m z.1 i (z.2 ())) 2 (hidden m J) := by
    have meas : Measurable fun (z : EuclideanSpace ℝ ι × (Unit → ℝ)) (_ : Unit) =>
        z.1 i + z.2 () :=
      Measurable.of_eval fun _ =>
        Measurable.add (by fun_prop) ((measurable_pi_apply ()).comp measurable_snd)
    exact memLp_of_signs meas (fun _ => √(m.2 i)) fun x => x ()
  have int : Integrable (fun z => noisySign m z.1 i (z.2 ()) * z.1 j) (hidden m J) :=
    signs.integrable_mul (memLp_number J j)
  have same : (fun z => √(m.2 i) * ((if 0 ≤ copies J (.inr ()) z then 1 else -1) *
      copies J (.inl j) z)) = fun z => noisySign m z.1 i (z.2 ()) * z.1 j := by
    ext z
    change √(m.2 i) * ((if 0 ≤ z.1 i + z.2 () then 1 else -1) * (z.1 j + 0)) =
      √(m.2 i) * (if 0 ≤ z.1 i + z.2 () then 1 else -1) * z.1 j
    ring
  rw [same]
  unfold hidden at int ⊢
  rw [integral_prod _ int]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [integral_mul_const, integral_signLaw]
  congr 1
  exact (integral_comp_eval (μ := fun _ : Unit => noise m i) (i := ())
    (measurable_noisySign g i).aestronglyMeasurable).symm

/-- A target depending only on the latent vector has the same scaled covariances
against noisy copies as against the original coordinates. Conditional predictors
may use any measurable square-integrable function of the selected copies. -/
theorem sq_mul_linearResidual_noisy_le [DecidableEq Λ] {D : Set (ι → ℝ)}
    (hm : m ∈ momentsIn D) (J : Λ → ι) (A : Finset (ι ⊕ Λ)) (b : ι → ℝ)
    {q : (A → ℝ) → ℝ} (hq : Measurable q)
    (hq2 : MemLp (fun z => q fun k => copies J k z) 2 (hidden m J))
    {T : EuclideanSpace ℝ ι → ℝ} (hT : MemLp T 2 (multivariateGaussian 0 m.1))
    {c : ℝ} (number : ∀ j : ι, ∫ z, T z.1 * z.1 j ∂hidden m J = c * ∑ i, m.1 j i * b i) :
    c ^ 2 * linearResidual (noisyCovariance J m) A (Sum.elim b 0) ≤
      ∫ z, (q (fun k => copies J k z) - T z.1) ^ 2 ∂hidden m J := by
  have hT' : MemLp (fun z => T z.1) 2 (hidden m J) := hT.comp_fst _
  have useless (k : ι ⊕ Λ) : ∫ z, T z.1 * noisePart k z ∂hidden m J = 0 := by
    rcases k with i | l
    · simp [noisePart]
    · unfold hidden
      simp only [noisePart, Sum.elim_inr]
      rw [integral_prod_mul T fun y : Λ → ℝ => y l, integral_eval]
      have : ∫ t, t ∂noise m (J l) = 0 := integral_id_gaussianReal
      rw [this, mul_zero]
  have hTG (k : ι ⊕ Λ) : ∫ z, T z.1 * copies J k z ∂hidden m J =
      c * (noisyCovariance J m *ᵥ Sum.elim b 0) k := by
    have i₁ : Integrable (fun z => T z.1 * z.1 (Sum.elim id J k)) (hidden m J) :=
      hT'.integrable_mul (memLp_number J _)
    have i₂ : Integrable (fun z => T z.1 * noisePart k z) (hidden m J) :=
      hT'.integrable_mul (memLp_noisePart J k)
    simp only [copies, mul_add]
    rw [integral_add i₁ i₂, number, useless, add_zero]
    congr 1
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    rcases k with i | l <;> simp [noisyCovariance, diagonal_apply]
  exact sq_mul_linearResidual_le (hasGaussianLaw_copies J) (integral_copies J)
    (covariance_copies hm.1 hm.2.2 J) A (Sum.elim b 0) hq hq2 hT' hTG

/-- **The floor for one draw.** Let `g` be a normal vector with the covariance matrix `M`. Every
outcome of `i` has the size `√(s i)` and the sign of `g i` plus its own noise. The place `l` shows
an outcome of `J (e l)`. Then the mean error of every method is at least `2 / π` times the error of
the best linear prediction from the noisy copies. -/
theorem two_div_pi_mul_linearResidual_noisy_le [DecidableEq Λ] {D : Set (ι → ℝ)}
    (hm : m ∈ momentsIn D) (J : Λ → ι) {S : Type*} [Fintype S] {e : S → Λ}
    (he : Function.Injective e) {A : Finset (ι ⊕ Λ)} (mem : ∀ l, .inr (e l) ∈ A) (b : ι → ℝ)
    (Q : (S → ℝ) → ℝ) :
    Integrable (fun g : EuclideanSpace ℝ ι => ∫ y, (Q y - ∑ i, b i * ∫ t, t ∂signLaw m g i) ^ 2
      ∂Measure.pi fun l => signLaw m g (J (e l))) (multivariateGaussian 0 m.1) ∧
    2 / π * linearResidual (noisyCovariance J m) A (Sum.elim b 0) ≤
      ∫ g : EuclideanSpace ℝ ι, ∫ y, (Q y - ∑ i, b i * ∫ t, t ∂signLaw m g i) ^ 2
        ∂Measure.pi (fun l => signLaw m g (J (e l))) ∂multivariateGaussian 0 m.1 := by
  let T : EuclideanSpace ℝ ι → ℝ := fun g => ∑ i, b i * ∫ t, t ∂signLaw m g i
  have hT : MemLp T 2 (multivariateGaussian 0 m.1) :=
    memLp_finsetSum _ fun i _ => (memLp_mean_signLaw i).const_mul (b i)
  have hT' : MemLp (fun z => T z.1) 2 (hidden m J) := hT.comp_fst _
  let q : (A → ℝ) → ℝ := fun y =>
    Q fun l => √(m.2 (J (e l))) * if 0 ≤ y ⟨.inr (e l), mem l⟩ then 1 else -1
  have hq : Measurable q :=
    (measurable_and_bounded_of_signs (fun l => √(m.2 (J (e l)))) Q).1.comp
      (Measurable.of_eval fun l => measurable_pi_apply (⟨.inr (e l), mem l⟩ : A))
  have hq2 : MemLp (fun z => q fun k => copies J k z) 2 (hidden m J) := by
    have meas : Measurable fun (z : EuclideanSpace ℝ ι × (Λ → ℝ)) (l : S) =>
        copies J (.inr (e l)) z :=
      Measurable.of_eval fun l => by
        unfold copies noisePart
        exact Measurable.add (by fun_prop) ((measurable_pi_apply _).comp measurable_snd)
    exact memLp_of_signs meas _ Q
  have number (j : ι) : ∫ z, T z.1 * z.1 j ∂hidden m J = √(2 / π) * ∑ i, m.1 j i * b i := by
    have int (i : ι) : Integrable (fun g : EuclideanSpace ℝ ι =>
        b i * ((∫ t, t ∂signLaw m g i) * g j)) (multivariateGaussian 0 m.1) :=
      ((memLp_mean_signLaw i).integrable_mul
        ((hasGaussianLaw_coordinates m.1).eval j).memLp_two).const_mul _
    unfold hidden
    rw [integral_fun_fst fun g : EuclideanSpace ℝ ι => T g * g j]
    simp only [T, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun i _ => int i]
    simp only [integral_const_mul, integral_mean_signLaw_mul hm.1 hm.2.2, probReal_univ, one_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hm.1.isHermitian.apply i j]
    simp only [star_trivial]
    ring
  have floor := sq_mul_linearResidual_noisy_le hm J A b hq hq2 hT number
  rw [sq_sqrt (by positivity : 0 ≤ 2 / π)] at floor
  have int : Integrable (fun z => (q (fun k => copies J k z) - T z.1) ^ 2) (hidden m J) :=
    (hq2.sub hT').integrable_sq
  have given (g : EuclideanSpace ℝ ι) :
      ∫ y, (q (fun k => copies J k (g, y)) - T g) ^ 2 ∂Measure.pi (fun l => noise m (J l)) =
        ∫ y, (Q y - ∑ i, b i * ∫ t, t ∂signLaw m g i) ^ 2
          ∂Measure.pi fun l => signLaw m g (J (e l)) :=
    integral_noisySign_pi J g he fun y => (Q y - T g) ^ 2
  unfold hidden at int floor
  rw [integral_prod _ int] at floor
  have left := int.integral_prod_left
  simp only [given] at floor left
  exact ⟨left, floor⟩

end Draw

section Main

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
  {p : Ω → ℝ}

/-- **Random outcomes with bounded second moments.** Let `D` be a convex and compact set of lists of
second moments. Some weights have this property. For every method `Q` there are laws `P` with second
moments in `D` such that the error of the weighting is at most `π / 2` times the error of `Q` at
`P`. This holds for the weighting at all laws whose second moments are at most those of a list in
`D`. -/
theorem exists_weights_of_second_moments_le (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) {D : Set (ι → ℝ)} (cD : Convex ℝ D) (kD : IsCompact D)
    (ne : (squaresIn D).Nonempty) :
    ∃ w : (ω : Ω) → S ω → ℝ, ∀ Q : Method S, ∃ P ∈ outcomeLaws D, (∀ i, ∃ a, P i {a, -a} = 1) ∧
      ∀ P' : ι → Measure ℝ,
        (∀ i, IsProbabilityMeasure (P' i) ∧ Integrable (fun t => t ^ 2) (P' i)) →
          ∀ s ∈ D, (∀ i, ∫ t, t ^ 2 ∂P' i ≤ s i) →
            outcomeError p J b (weighting w) P' ≤ π / 2 * outcomeError p J b Q P := by
  classical
  obtain ⟨x₀, hx₀⟩ := ne
  let J' : (Σ ω, S ω) → ι := fun l => J l.1 l.2
  have fixed : (vecMulVec x₀ x₀, fun i => x₀ i ^ 2) ∈ momentsIn D :=
    ⟨by simpa using posSemidef_vecMulVec_self_star x₀, hx₀, fun i => by simp [vecMulVec_apply, sq]⟩
  obtain ⟨W, _, ⟨m, hm, rfl⟩, bound⟩ := exists_weights_le_linearResidual hp.nonneg
    (S := noisyCovariance J' '' momentsIn D) ⟨_, _, fixed, rfl⟩
    ((convex_momentsIn cD).is_linear_image (isLinearMap_noisyCovariance J'))
    ((isCompact_momentsIn kD).image (continuous_noisyCovariance J'))
    (by rintro _ ⟨m, hm, rfl⟩; exact posSemidef_noisyCovariance J' hm)
    (seenPlaces ι S) (fun ω => Sum.elim (b ω) 0)
  refine ⟨fun ω l => W ω (.inr ⟨ω, l⟩), fun Q => ?_⟩
  have draw (ω : Ω) := two_div_pi_mul_linearResidual_noisy_le hm J' (e := fun l : S ω => ⟨ω, l⟩)
    (fun l l' h => by simpa using h) (A := seenPlaces ι S ω)
    (fun l => inr_mem_seenPlaces.2 rfl) (b ω) (Q ω)
  have int : Integrable (fun g : EuclideanSpace ℝ ι => outcomeError p J b Q (signLaw m g))
      (multivariateGaussian 0 m.1) :=
    integrable_finsetSum _ fun ω _ => (draw ω).1.const_mul (p ω)
  obtain ⟨g, hg⟩ := exists_integral_le int
  refine ⟨signLaw m g, signLaw_mem hm g, fun i => ⟨_, signLaw_pair g i⟩, fun P hP s hs le => ?_⟩
  have means : (vecMulVec (fun i => ∫ t, t ∂P i) (fun i => ∫ t, t ∂P i), s) ∈ momentsIn D := by
    refine ⟨by simpa using posSemidef_vecMulVec_self_star fun i => ∫ t, t ∂P i, hs, fun i => ?_⟩
    have := (hP i).1
    have mem : MemLp (fun t => t) 2 (P i) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (hP i).2
    have := (variance_eq_sub mem).symm.trans_ge (variance_nonneg _ _)
    simp only [vecMulVec_apply, Pi.pow_apply] at this ⊢
    linarith [sq (∫ t, t ∂P i), le i]
  rw [outcomeError_weighting p J b W (fun i => (hP i).1) fun i => (hP i).2]
  refine le_trans ?_ ((bound _ ⟨_, means, rfl⟩).trans ?_)
  · exact Finset.sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (form_noisyCovariance_mono J' _ le _) (hp.nonneg ω)
  have floor : 2 / π * expectation p (fun ω => linearResidual (noisyCovariance J' m)
      (seenPlaces ι S ω) (Sum.elim (b ω) 0)) ≤ outcomeError p J b Q (signLaw m g) := by
    refine le_trans ?_ hg
    simp only [outcomeError, expectation]
    rw [integral_finsetSum _ fun ω _ => (draw ω).1.const_mul (p ω), Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [integral_const_mul]
    calc 2 / π * (p ω * linearResidual (noisyCovariance J' m) (seenPlaces ι S ω)
          (Sum.elim (b ω) 0))
        = p ω * (2 / π * linearResidual (noisyCovariance J' m) (seenPlaces ι S ω)
          (Sum.elim (b ω) 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (draw ω).2 (hp.nonneg ω)
  calc expectation p (fun ω => linearResidual (noisyCovariance J' m) (seenPlaces ι S ω)
        (Sum.elim (b ω) 0))
      = π / 2 * (2 / π * expectation p fun ω => linearResidual (noisyCovariance J' m)
        (seenPlaces ι S ω) (Sum.elim (b ω) 0)) := by field_simp
    _ ≤ π / 2 * outcomeError p J b Q (signLaw m g) := by gcongr

/-- **Random outcomes with known bounds.** Suppose every outcome of `i` lies between `-B i` and
`B i`. Then some weights are within a factor `π / 2` of every method. The laws `P` that are hard for
a given method have the two values `B i` and `-B i` only. -/
theorem exists_weights_of_outcomes_abs_le (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (B : ι → ℝ) :
    ∃ w : (ω : Ω) → S ω → ℝ, ∀ Q : Method S, ∃ P : ι → Measure ℝ,
      (∀ i, IsProbabilityMeasure (P i) ∧ P i {B i, -B i} = 1) ∧
        ∀ P' : ι → Measure ℝ, (∀ i, IsProbabilityMeasure (P' i) ∧ ∀ᵐ t ∂P' i, |t| ≤ B i) →
          outcomeError p J b (weighting w) P' ≤ π / 2 * outcomeError p J b Q P := by
  obtain ⟨w, hw⟩ := exists_weights_of_second_moments_le hp J b
    (convex_singleton fun i => B i ^ 2) isCompact_singleton ⟨B, rfl⟩
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨P, ⟨prob, moments⟩, two, bound⟩ := hw Q
  refine ⟨P, fun i => ⟨(prob i).1, ?_⟩, fun P' hP' => bound P' (fun i => ⟨(hP' i).1, ?_⟩) _ rfl
    fun i => ?_⟩
  · have := (prob i).1
    obtain ⟨a, ha⟩ := two i
    have value : ∀ᵐ t ∂P i, t ^ 2 = a ^ 2 := by
      have : ({a, -a} : Set ℝ) ∈ ae (P i) :=
        (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).2 ha
      filter_upwards [this] with t ht
      rcases ht with rfl | rfl
      · rfl
      · exact neg_sq a
    have second : ∫ t, t ^ 2 ∂P i = a ^ 2 := by
      rw [integral_congr_ae value]
      simp
    have square : a ^ 2 = B i ^ 2 := second.symm.trans (congrFun moments i)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 square with h | h
    · rwa [← h]
    · rwa [h, neg_neg, Set.pair_comm] at ha
  · have := (hP' i).1
    refine .of_bound (by fun_prop) (B i ^ 2) ?_
    filter_upwards [(hP' i).2] with t ht
    rw [norm_pow]
    exact pow_le_pow_left₀ (abs_nonneg t) ht 2
  · have := (hP' i).1
    calc ∫ t, t ^ 2 ∂P' i ≤ ∫ _, B i ^ 2 ∂P' i := by
          refine integral_mono_of_nonneg (.of_forall fun t => sq_nonneg t) (integrable_const _) ?_
          filter_upwards [(hP' i).2] with t ht
          exact (sq_abs t).symm.trans_le (pow_le_pow_left₀ (abs_nonneg t) ht 2)
      _ = B i ^ 2 := by simp

end Main

/-- **Random outcomes: the best weighting is within a factor `π / 2` of every method.** -/
theorem weightingWithinHalfPiOutcomes : WeightingWithinHalfPiOutcomes.{u, v, w} := by
  intro Ω ι S _ _ _ p J b D hp cD kD ne
  obtain ⟨w, hw⟩ := exists_weights_of_second_moments_le hp J b cD kD ne
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨P, hP, two, bound⟩ := hw Q
  exact ⟨P, hP, two, fun P' hP' => bound P' hP'.1 _ hP'.2 fun i => le_rfl⟩

/-! ### Fixed numbers and random outcomes -/

section Means

open Finset Filter Topology

/-- Fixed numbers are the special case of outcomes that take one value only. -/
theorem outcomeError_dirac {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S)
    (x : ι → ℝ) :
    outcomeError p J b Q (fun i => Measure.dirac (x i)) =
      expectation p fun ω => (Q ω (fun l => x (J ω l)) - ∑ i, b ω i * x i) ^ 2 := by
  refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  simp only [pi_dirac_eq, integral_dirac]

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- Independent outcomes at different places `e l` are a part of the independent outcomes at all
places. -/
theorem map_comp_pi_of_injective {S : Type*} [Fintype S] {P : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (P i)] {e : S → ι} (he : Function.Injective e) :
    (Measure.pi P).map (fun y l => y (e l)) = Measure.pi fun l => P (e l) := by
  have ind : iIndepFun (fun (i : ι) (y : ι → ℝ) => y i) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  rw [(ind.precomp he).map_fun_eq_pi_map fun l => (measurable_pi_apply _).aemeasurable]
  exact congrArg _ (funext fun l => (measurePreserving_eval P (e l)).map_eq)

/-- A method that uses only the outcomes at the places `e ω l` has the error that it has if only
these outcomes are drawn. -/
theorem outcomeError_comp_of_injective {S S' : Ω → Type*} [∀ ω, Fintype (S ω)]
    [∀ ω, Fintype (S' ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) {Q : Method S'}
    (hQ : ∀ ω, Measurable (Q ω)) {e : (ω : Ω) → S' ω → S ω} (he : ∀ ω, Function.Injective (e ω))
    {P : ι → Measure ℝ} (hP : ∀ i, IsProbabilityMeasure (P i)) :
    outcomeError p J b (fun ω y => Q ω fun l => y (e ω l)) P =
      outcomeError p (fun ω l => J ω (e ω l)) b Q P := by
  refine sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  beta_reduce
  rw [← map_comp_pi_of_injective (P := fun l => P (J ω l)) (he ω), integral_map]
  · exact (Measurable.of_eval fun l => measurable_pi_apply _).aemeasurable
  · exact (((hQ ω).sub_const _).pow_const 2).aestronglyMeasurable

private theorem le_sq_sqrt_add_sqrt {X E V : ℝ} (hE : 0 ≤ E) (hV : 0 ≤ V)
    (h : ∀ s > 0, X ≤ (1 + s) * E + (1 + 1 / s) * V) : X ≤ (√E + √V) ^ 2 := by
  have key : ∀ δ > 0, X ≤ (√E + √V + 2 * δ) ^ 2 := by
    intro δ hδ
    have a := sqrt_nonneg E
    have b := sqrt_nonneg V
    have e : E ≤ (√E + δ) ^ 2 := by
      nlinarith [sq_sqrt hE]
    have v : V ≤ (√V + δ) ^ 2 := by
      nlinarith [sq_sqrt hV]
    calc X ≤ _ := h ((√V + δ) / (√E + δ)) (by positivity)
      _ ≤ (1 + (√V + δ) / (√E + δ)) * (√E + δ) ^ 2 +
          (1 + 1 / ((√V + δ) / (√E + δ))) * (√V + δ) ^ 2 := by gcongr
      _ = _ := by
          field_simp
          ring
  have cont : Continuous fun δ : ℝ => (√E + √V + 2 * δ) ^ 2 := by fun_prop
  have lim := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono key)

/-- **A method for fixed numbers is nearly as good for random outcomes.** Suppose the error of the
method `Q` is at most `E` for all fixed numbers with `|y i| ≤ B i`. Now only independent outcomes in
these bounds are seen, and the combination of their means is wanted. Then the root of the error
grows by at most the root of `∑ i, (b i * B i) ^ 2`. For the mean of `N` numbers between `-1` and
`1` this is `1 / √N`. -/
theorem outcomeError_le_of_samplingError_le {p : Ω → ℝ} (hp : IsProbVec p) (A : Ω → Finset ι)
    (b : Ω → ι → ℝ) (B : ι → ℝ) {Q : Method fun ω => ↥(A ω)} (hQ : ∀ ω, Measurable (Q ω)) {E : ℝ}
    (small : ∀ y : ι → ℝ, (∀ i, |y i| ≤ B i) → samplingError p A b Q y ≤ E) {P : ι → Measure ℝ}
    (hP : ∀ i, IsProbabilityMeasure (P i) ∧ ∀ᵐ t ∂P i, |t| ≤ B i) :
    outcomeError p (fun ω (i : A ω) => (i : ι)) b Q P ≤
      (√E + √(expectation p fun ω => ∑ i, (b ω i * B i) ^ 2)) ^ 2 := by
  have prob (i : ι) := (hP i).1
  let μ (i : ι) : ℝ := ∫ t, t ∂P i
  have mem (i : ι) : MemLp (fun t => t) 2 (P i) := .of_bound (by fun_prop) (B i) (hP i).2
  have mem_all (i : ι) : MemLp (fun y : ι → ℝ => y i) 2 (Measure.pi P) :=
    (mem i).comp_measurePreserving (measurePreserving_eval P i)
  -- all outcomes lie in the bounds
  have box : ∀ᵐ y ∂Measure.pi P, ∀ i, |y i| ≤ B i :=
    ae_all_iff.2 fun i => (measurePreserving_eval P i).quasiMeasurePreserving.ae (hP i).2
  -- the distance of the method from the combination of the outcomes themselves
  let F (ω : Ω) (y : ι → ℝ) : ℝ := p ω * (Q ω (fun i => y i) - ∑ i, b ω i * y i) ^ 2
  have F_nonneg (ω : Ω) (y : ι → ℝ) : 0 ≤ F ω y := mul_nonneg (hp.nonneg ω) (sq_nonneg _)
  have F_le : ∀ᵐ y ∂Measure.pi P, ∑ ω, F ω y ≤ E := box.mono fun y hy => small y hy
  have F_meas (ω : Ω) : Measurable (F ω) := by
    have : Measurable fun y : ι → ℝ => Q ω fun i : A ω => y i :=
      (hQ ω).comp (Measurable.of_eval fun i => measurable_pi_apply _)
    fun_prop
  have F_int (ω : Ω) : Integrable (F ω) (Measure.pi P) := by
    refine .of_bound (F_meas ω).aestronglyMeasurable E (F_le.mono fun y hy => ?_)
    rw [norm_of_nonneg (F_nonneg ω y)]
    exact (single_le_sum (f := fun ω => F ω y) (fun ω _ => F_nonneg ω y) (mem_univ ω)).trans hy
  have F_sum : ∑ ω, ∫ y, F ω y ∂Measure.pi P ≤ E := by
    rw [← integral_finsetSum _ fun ω _ => F_int ω]
    calc _ ≤ ∫ _, E ∂Measure.pi P :=
          integral_mono_ae (integrable_finsetSum _ fun ω _ => F_int ω) (integrable_const E) F_le
      _ = E := by simp
  -- the distance of this combination from the combination of the means
  let G (ω : Ω) (y : ι → ℝ) : ℝ := p ω * (∑ i, b ω i * y i - ∑ i, b ω i * μ i) ^ 2
  have G_int (ω : Ω) : Integrable (G ω) (Measure.pi P) :=
    (((memLp_finsetSum _ fun i _ => (mem_all i).const_mul (b ω i)).sub
      (memLp_const (∑ i, b ω i * μ i))).integrable_sq).const_mul (p ω)
  have G_sum : ∑ ω, ∫ y, G ω y ∂Measure.pi P ≤ expectation p fun ω => ∑ i, (b ω i * B i) ^ 2 := by
    refine sum_le_sum fun ω _ => ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg ω)
    rw [integral_sq_sum_mul_sub mem]
    simp only [μ, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    refine sum_le_sum fun i _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have : ∫ t, t ^ 2 ∂P i ≤ ∫ _, B i ^ 2 ∂P i :=
      integral_mono_of_nonneg (.of_forall fun t => sq_nonneg t) (integrable_const _)
        ((hP i).2.mono fun t ht => (sq_abs t).symm.trans_le (pow_le_pow_left₀ (abs_nonneg t) ht 2))
    simp only [integral_const, probReal_univ, one_smul] at this
    linarith [sq_nonneg (∫ t, t ∂P i)]
  -- both distances together
  refine le_sq_sqrt_add_sqrt ((sum_nonneg fun ω _ => integral_nonneg (F_nonneg ω)).trans F_sum)
    (expectation_nonneg hp.nonneg fun ω => sum_nonneg fun i _ => sq_nonneg _) fun s hs => ?_
  calc _ = ∑ ω, ∫ y : ι → ℝ, p ω * (Q ω (fun i => y i) - ∑ i, b ω i * μ i) ^ 2 ∂Measure.pi P := by
        rw [← outcomeError_comp_of_injective (S := fun _ => ι) p (fun _ i => i) b hQ
          (e := fun _ i => i) (fun _ => Subtype.val_injective) prob]
        exact sum_congr rfl fun ω _ => (integral_const_mul _ _).symm
    _ ≤ ∑ ω, ∫ y, ((1 + s) * F ω y + (1 + 1 / s) * G ω y) ∂Measure.pi P := by
        refine sum_le_sum fun ω _ => integral_mono_of_nonneg
          (.of_forall fun y => mul_nonneg (hp.nonneg ω) (sq_nonneg _))
          (((F_int ω).const_mul _).add ((G_int ω).const_mul _)) (.of_forall fun y => ?_)
        have split (X Y : ℝ) : (X + Y) ^ 2 ≤ (1 + s) * X ^ 2 + (1 + 1 / s) * Y ^ 2 := by
          have : (1 + s) * X ^ 2 + (1 + 1 / s) * Y ^ 2 - (X + Y) ^ 2 = (s * X - Y) ^ 2 / s := by
            field_simp
            ring
          linarith [div_nonneg (sq_nonneg (s * X - Y)) hs.le]
        have := mul_le_mul_of_nonneg_left (split (Q ω (fun i => y i) - ∑ i, b ω i * y i)
          (∑ i, b ω i * y i - ∑ i, b ω i * μ i)) (hp.nonneg ω)
        rw [sub_add_sub_cancel] at this
        refine this.trans_eq ?_
        simp only [F, G]
        ring
    _ = (1 + s) * ∑ ω, ∫ y, F ω y ∂Measure.pi P +
          (1 + 1 / s) * ∑ ω, ∫ y, G ω y ∂Measure.pi P := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun ω _ => ?_
        rw [integral_add ((F_int ω).const_mul _) ((G_int ω).const_mul _)]
        exact congrArg₂ _ (integral_const_mul _ _) (integral_const_mul _ _)
    _ ≤ _ := by gcongr

end Means

/-! ### Outcomes that are `1` or `-1` -/

section Signs

open WeightedMeans.Foundations.Choice (boolSign)

/-- The law of one outcome with the values `1` and `-1` is the law of the sign of a bit. -/
private theorem map_boolSign_of_signs {P : Measure ℝ} [IsProbabilityMeasure P] (h : P {1, -1} = 1) :
    IsProbabilityMeasure (P.map fun t => decide (0 < t)) ∧
      (P.map fun t => decide (0 < t)).map (boolSign (R := ℝ)) = P ∧
        ∀ b, (P.map fun t => decide (0 < t)).real {b} = bernoulliVec (P.real {1}) b := by
  have two : ({1, -1} : Set ℝ) ∈ ae P :=
    (mem_ae_iff_prob_eq_one (Set.toFinite _).measurableSet).2 h
  have meas : Measurable fun t : ℝ => decide (0 < t) :=
    measurable_to_bool (by
      simpa [Set.preimage] using measurableSet_lt measurable_const measurable_id)
  have prob : IsProbabilityMeasure (P.map fun t => decide (0 < t)) :=
    (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).2 inferInstance
  have yes : (P.map fun t => decide (0 < t)).real {true} = P.real {1} := by
    rw [map_measureReal_apply meas (measurableSet_singleton _)]
    refine measureReal_congr ?_
    filter_upwards [two] with t ht
    change decide (0 < t) = true ↔ t = 1
    rcases ht with rfl | rfl <;> norm_num
  refine ⟨prob, ?_, fun b => ?_⟩
  · rw [Measure.map_map .of_discrete meas]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [two] with t ht
    rcases ht with rfl | rfl <;> simp [boolSign]
  · cases b
    · have : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
      rw [this, probReal_compl_eq_one_sub (measurableSet_singleton _), yes]
      rfl
    · exact yes

/-- The mean of an outcome with the values `1` and `-1` is twice the chance of `1` minus one. -/
theorem integral_of_signs {P : Measure ℝ} [IsProbabilityMeasure P] (h : P {1, -1} = 1) :
    ∫ t, t ∂P = 2 * P.real {1} - 1 := by
  obtain ⟨prob, same, chance⟩ := map_boolSign_of_signs h
  have bits : ∫ t, t ∂P = ∫ b, boolSign b ∂P.map fun t => decide (0 < t) := by
    nth_rewrite 1 [← same]
    exact integral_map Measurable.of_discrete.aemeasurable (f := fun t : ℝ => t) (by fun_prop)
  rw [bits, integral_fintype .of_finite]
  simp only [chance, Fintype.sum_bool, smul_eq_mul, bernoulliVec, ite_true, Bool.false_eq_true,
    ite_false, boolSign]
  ring

/-- An outcome that is always `1` or always `-1`. -/
theorem dirac_signs {a : ℝ} (h : |a| = 1) : Measure.dirac a ({1, -1} : Set ℝ) = 1 := by
  rw [Measure.dirac_apply' _ (Set.toFinite _).measurableSet]
  refine Set.indicator_of_mem ?_ _
  rcases eq_or_eq_neg_of_abs_eq h with one | one <;> simp [one]

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
variable [∀ ω, DecidableEq (S ω)]

/-- **Outcomes that are `1` or `-1`.** The error of any method is a finite sum over the lists of
signs. It depends on the laws of the outcomes only through the chances of `1`. -/
theorem outcomeError_of_signs (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S)
    {P : ι → Measure ℝ} (hP : ∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) :
    outcomeError p J b Q P = expectation p fun ω =>
      expectation (tensor fun l => bernoulliVec ((P (J ω l)).real {1})) fun σ =>
        (Q ω (fun l => boolSign (σ l)) - ∑ i, b ω i * (2 * (P i).real {1} - 1)) ^ 2 := by
  refine Finset.sum_congr rfl fun ω _ => congrArg (p ω * ·) ?_
  have prob (i : ι) := (hP i).1
  simp only [fun i => integral_of_signs (hP i).2]
  let bit (i : ι) : Measure Bool := (P i).map fun t => decide (0 < t)
  have bits (i : ι) := map_boolSign_of_signs (hP i).2
  have bit_prob (i : ι) : IsProbabilityMeasure (bit i) := (bits i).1
  have law : (Measure.pi fun l => bit (J ω l)).map (fun σ l => (boolSign (σ l) : ℝ)) =
      Measure.pi fun l => P (J ω l) := by
    have back (i : ι) : (bit i).map (boolSign (R := ℝ)) = P i := (bits i).2.1
    have (l : S ω) : SigmaFinite ((bit (J ω l)).map (boolSign (R := ℝ))) := by
      rw [back]
      infer_instance
    rw [Measure.pi_map_pi fun l => Measurable.of_discrete.aemeasurable]
    simp only [back]
  have all : Measurable fun (σ : S ω → Bool) l => (boolSign (σ l) : ℝ) := .of_discrete
  rw [← law, integral_map all.aemeasurable
    (aestronglyMeasurable_map_of_finite_range all (Set.finite_range _) _),
    integral_fintype .of_finite]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [measureReal_pi_singleton, smul_eq_mul]
  simp only [tensor, bit, (bits _).2.2]

end Signs

end

end WeightedMeans.Statistics.Estimation
