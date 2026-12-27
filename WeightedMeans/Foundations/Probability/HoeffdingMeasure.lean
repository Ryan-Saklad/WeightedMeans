module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! # Measure-level Hoeffding inequalities for independent bounded coordinates -/

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory Finset Real

noncomputable section

section Measure

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}

/-- **Hoeffding's inequality**, upper tail: independent variables with values
almost surely in `[a i, b i]` have a centered sum at least `t` with probability
at most `exp(-2 t² / ∑ (b i - a i)²)`. -/
theorem measureReal_sum_sub_integral_ge_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)} ≤
      exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  let Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ x, X i x ∂μ
  have indY : iIndepFun Y μ :=
    ind.comp (fun i z => z - ∫ x, X i x ∂μ) (fun _ => measurable_id.sub_const _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
    (c := fun i => (‖b i - a i‖₊ / 2) ^ 2) indY
    (fun i hi => hasSubgaussianMGF_of_mem_Icc (meas i) (range i hi)) ht
  refine h.trans_eq (congrArg exp ?_)
  have coe (i : ι) : (((‖b i - a i‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b i - a i) ^ 2 / 4 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
      div_pow, sq_abs]
    norm_num
  rw [NNReal.coe_sum]
  simp only [coe, ← Finset.sum_div]
  rw [show 2 * ((∑ i ∈ s, (b i - a i) ^ 2) / 4) = (∑ i ∈ s, (b i - a i) ^ 2) / 2 by ring,
    div_div_eq_mul_div]
  ring

/-- Hoeffding's inequality, lower tail. -/
theorem measureReal_sum_sub_integral_le_neg_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have indN : iIndepFun (fun i ω => -X i ω) μ := ind.comp (fun _ z => -z) (fun _ => measurable_neg)
  have rangeN (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, -X i ω ∈ Set.Icc (-b i) (-a i) := by
    filter_upwards [range i hi] with ω hω using ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have h := measureReal_sum_sub_integral_ge_le indN (fun i => (meas i).neg) rangeN ht
  have same : ∑ i ∈ s, (-a i - -b i) ^ 2 = ∑ i ∈ s, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [same] at h
  refine (le_of_eq (congrArg μ.real ?_)).trans h
  ext ω
  simp only [Set.mem_ofPred_eq, integral_neg]
  constructor <;> intro hω
  · have : ∑ i ∈ s, (-X i ω - -∫ x, X i x ∂μ) = -∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  · have : ∑ i ∈ s, (-X i ω - -∫ x, X i x ∂μ) = -∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at hω; linarith

/-- Hoeffding's inequality, two-sided. -/
theorem measureReal_abs_sum_sub_integral_ge_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have cover : {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ⊆
      {ω | t ≤ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)} ∪
        {ω | ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) ≤ -t} := by
    intro ω hω
    have hω' : t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)| := hω
    rcases le_abs'.mp hω' with h | h
    · exact Or.inr h
    · exact Or.inl h
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (measureReal_sum_sub_integral_ge_le ind meas range ht)
    (measureReal_sum_sub_integral_le_neg_le ind meas range ht)

/-- The exponent `-2 (n t)² / (n w)` of a sum of `n` coordinates with common
squared range `w` is the mean exponent `-2 n t² / w`; both sides read `0` when
`n = 0` or `w = 0`. -/
private theorem mean_exponent (n t w : ℝ) (hn : n ≠ 0) :
    -2 * (n * t) ^ 2 / (n * w) = -2 * n * t ^ 2 / w := by
  rw [show -2 * (n * t) ^ 2 = n * (-2 * n * t ^ 2) by ring, mul_div_mul_left _ _ hn]

/-- Two-sided Hoeffding for the mean of the coordinates of a finite family with
a common range: `P(t ≤ |mean X - mean E X|) ≤ 2 exp(-2 n t² / (b - a)²)`, where
`n` is the number of coordinates. -/
theorem measureReal_abs_mean_sub_ge_le [Fintype ι] (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) {lo hi : ℝ}
    (range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc lo hi) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i, X i ω) / Fintype.card ι - (∑ i, ∫ x, X i x ∂μ) / Fintype.card ι|} ≤
      2 * exp (-2 * Fintype.card ι * t ^ 2 / (hi - lo) ^ 2) := by
  set n := (Fintype.card ι : ℝ)
  rcases eq_or_ne n 0 with hn | hn
  · calc _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * exp (-2 * n * t ^ 2 / (hi - lo) ^ 2) := by
        rw [hn]; norm_num
  have npos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have h := measureReal_abs_sum_sub_integral_ge_le (s := univ) (a := fun _ => lo)
    (b := fun _ => hi) ind meas (fun i _ => range i) (mul_nonneg npos.le ht)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [mean_exponent _ _ _ hn] at h
  refine (le_of_eq (congrArg μ.real ?_)).trans h
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
  rw [← sub_div, abs_div, abs_of_pos npos, le_div_iff₀ npos, mul_comm]

/-- The union bound over a finite family of independent systems with a common
range: some mean deviates by at least `t` with probability at most
`2 |K| exp(-2 n t² / (hi - lo)²)`. Different systems may share randomness. -/
theorem measureReal_exists_abs_mean_sub_ge_le [Fintype ι] {K : Type*} [Fintype K]
    {Y : K → ι → Ω → ℝ} (ind : ∀ k, iIndepFun (Y k) μ) (meas : ∀ k i, AEMeasurable (Y k i) μ)
    {lo hi : ℝ} (range : ∀ k i, ∀ᵐ ω ∂μ, Y k i ω ∈ Set.Icc lo hi) (ht : 0 ≤ t) :
    μ.real {ω | ∃ k, t ≤ |(∑ i, Y k i ω) / Fintype.card ι -
        (∑ i, ∫ x, Y k i x ∂μ) / Fintype.card ι|} ≤
      2 * Fintype.card K * exp (-2 * Fintype.card ι * t ^ 2 / (hi - lo) ^ 2) := by
  have eq : {ω | ∃ k, t ≤ |(∑ i, Y k i ω) / Fintype.card ι -
      (∑ i, ∫ x, Y k i x ∂μ) / Fintype.card ι|} =
      ⋃ k, {ω | t ≤ |(∑ i, Y k i ω) / Fintype.card ι -
        (∑ i, ∫ x, Y k i x ∂μ) / Fintype.card ι|} := by
    ext ω; simp
  rw [eq]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  calc _ ≤ ∑ _k : K, 2 * exp (-2 * Fintype.card ι * t ^ 2 / (hi - lo) ^ 2) :=
        Finset.sum_le_sum fun k _ =>
          measureReal_abs_mean_sub_ge_le (ind k) (meas k) (range k) ht
    _ = _ := by simp [nsmul_eq_mul, mul_assoc, mul_left_comm]

end Measure

end

end WeightedMeans.Foundations.Probability
