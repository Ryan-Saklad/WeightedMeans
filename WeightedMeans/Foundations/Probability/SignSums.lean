module

public import WeightedMeans.Foundations.Probability.SignSumsCore
import WeightedMeans.Foundations.Probability.GaussianSigns
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

@[expose] public section

/-! # Sums of fixed numbers with random signs

Finitely many fixed numbers `c i` get fair and independent signs. The sum with these signs is
`∑ i, c i * boolSign (u i)`, where `u` is uniform on `ι → Bool`.

* `expectation_uniformVec_sign_sum_sq`: the mean square of the sum is `∑ i, c i ^ 2`.
* `expectation_uniformVec_cos_sign_sum`: the mean of the cosine of the sum is `∏ i, cos (c i)`.
* `expectation_uniformVec_abs_sign_sum_le`: the mean absolute value of the sum is at most
  `√(2 / π)` times the root of `∑ i, c i ^ 2`, plus the largest `|c i|`.

For a normal variable with mean zero and the same variance, the mean absolute value is the first
term of this bound. The second term cannot be dropped. A sum with a single number `c` has the mean
absolute value `|c|`, and this is more than `√(2 / π) * |c|` unless `c` is zero.

The proof of the bound uses cosines. For `|y| ≤ 2 * π` the value `|y| - y ^ 2 / (2 * π)` is the sum
of `2 / π * (1 - cos (k * y)) / k ^ 2` over all `k ≥ 1`. Here `y` is a small multiple of the sum
with random signs. Its square has a small mean, and the means of the cosines are products of
cosines. These products are close to the values for a normal variable.
-/

namespace WeightedMeans.Foundations.Probability

open Finset MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision

/-! ### The absolute value as a sum of cosines -/

/-- One term of the sum of cosines for the absolute value. -/
private noncomputable def cosTerm (k : ℕ) (y : ℝ) : ℝ :=
  (1 - cos ((k + 1 : ℕ) * y)) / ((k + 1 : ℕ) : ℝ) ^ 2

/-- The first `K` terms of the sum of cosines for the absolute value. -/
private noncomputable def cosSum (K : ℕ) (y : ℝ) : ℝ := 2 / π * ∑ k ∈ range K, cosTerm k y

private theorem hasSum_cosTerm {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 * π) :
    HasSum (fun k => cosTerm k y) (π * y / 2 - y ^ 2 / 4) := by
  have two_pi : 0 < 2 * π := by positivity
  have hx : y / (2 * π) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one two_pi).2 h1⟩
  have value : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (y / (2 * π)) =
      (y / (2 * π)) ^ 2 - y / (2 * π) + 1 / 6 := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial,
      _root_.bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    norm_num
    ring
  have shifted := (hasSum_nat_add_iff' 1).2
    (hasSum_zeta_two.sub (hasSum_one_div_nat_pow_mul_cos one_ne_zero hx))
  convert shifted using 1
  · funext k
    have : 2 * π * ((k + 1 : ℕ) : ℝ) * (y / (2 * π)) = ((k + 1 : ℕ) : ℝ) * y := by field_simp
    rw [cosTerm, mul_one, this]
    ring
  · rw [mul_one, value]
    simp only [Finset.sum_range_one, Nat.cast_zero, Nat.factorial]
    norm_num
    field_simp
    ring

private theorem cosTerm_nonneg (k : ℕ) (y : ℝ) : 0 ≤ cosTerm k y :=
  div_nonneg (sub_nonneg.2 (cos_le_one _)) (sq_nonneg _)

private theorem cosTerm_le (k : ℕ) (y : ℝ) : cosTerm k y ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (by linarith [neg_one_le_cos ((k + 1 : ℕ) * y)]) (sq_nonneg _)

private theorem cosSum_abs (K : ℕ) (y : ℝ) : cosSum K |y| = cosSum K y := by
  have same (k : ℕ) : cos ((k + 1 : ℕ) * |y|) = cos ((k + 1 : ℕ) * y) := by
    rw [← cos_abs ((k + 1 : ℕ) * y), abs_mul, Nat.abs_cast]
  simp only [cosSum, cosTerm, same]

private theorem cosSum_nonneg (K : ℕ) (y : ℝ) : 0 ≤ cosSum K y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => cosTerm_nonneg k y)

private theorem cosSum_le_abs (K : ℕ) (y : ℝ) : cosSum K y ≤ |y| := by
  rw [← cosSum_abs]
  generalize |y| = z, abs_nonneg y = hz
  have pos := pi_pos
  rcases le_or_gt z (2 * π) with small | large
  · have h := sum_le_hasSum (range K) (fun k _ => cosTerm_nonneg k z) (hasSum_cosTerm hz small)
    calc cosSum K z ≤ 2 / π * (π * z / 2) :=
          mul_le_mul_of_nonneg_left (h.trans (by nlinarith [sq_nonneg z])) (by positivity)
      _ = z := by field_simp
  · have zeta := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    have h := sum_le_hasSum (range K) (fun k _ => by positivity) zeta
    calc cosSum K z ≤ 2 / π * ∑ k ∈ range K, 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => cosTerm_le k z) (by positivity)
      _ = 4 / π * ∑ k ∈ range K, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 4 / π * (π ^ 2 / 6) := by
          refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
          simp
      _ = 2 / 3 * π := by field_simp; ring
      _ ≤ z := by linarith

private theorem sum_cosTerm_le {K : ℕ} (hK : 0 < K) (y : ℝ) {M : ℕ} (hM : K ≤ M) :
    ∑ k ∈ range M, cosTerm k y ≤
      ∑ k ∈ range K, cosTerm k y + 2 / (K : ℝ) - 2 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => linarith
  | succ M hM ih =>
    have pos : (0 : ℝ) < M := by exact_mod_cast hK.trans_le hM
    have step : 2 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 2 / (M : ℝ) - 2 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Finset.sum_range_succ]
    linarith [cosTerm_le M y]

private theorem abs_le_cosSum {K : ℕ} (hK : 0 < K) (y : ℝ) :
    |y| ≤ cosSum K y + 4 / (π * K) + y ^ 2 / (2 * π) := by
  rw [← cosSum_abs, ← sq_abs y]
  generalize |y| = z, abs_nonneg y = hz
  have pos := pi_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rcases le_or_gt z (2 * π) with small | large
  · have h : π * z / 2 - z ^ 2 / 4 ≤ ∑ k ∈ range K, cosTerm k z + 2 / (K : ℝ) := by
      refine le_of_tendsto (hasSum_cosTerm hz small).tendsto_sum_nat
        (Filter.eventually_atTop.2 ⟨K, fun M hM => (sum_cosTerm_le hK z hM).trans ?_⟩)
      have : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
      linarith
    have scaled := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)
    have left : 2 / π * (π * z / 2 - z ^ 2 / 4) = z - z ^ 2 / (2 * π) := by field_simp; ring
    have right : 2 / π * (∑ k ∈ range K, cosTerm k z + 2 / (K : ℝ)) =
        cosSum K z + 4 / (π * K) := by
      rw [cosSum]
      field_simp
      ring
    linarith
  · have h1 := cosSum_nonneg K z
    have h2 : 0 ≤ 4 / (π * K) := by positivity
    have h3 : z ≤ z ^ 2 / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ### Means for a normal variable -/

private theorem integral_cos_gaussianReal (s : ℝ) :
    ∫ x, cos (s * x) ∂gaussianReal 0 1 = exp (-(s ^ 2 / 2)) := by
  have bounded : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := integral_re bounded
  rw [← charFun_apply_real, charFun_gaussianReal] at h
  have left (x : ℝ) : RCLike.re (Complex.exp (s * x * Complex.I)) = cos (s * x) := by
    rw [← Complex.ofReal_mul]
    exact Complex.exp_ofReal_mul_I_re _
  have right : (s : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (s : ℂ) ^ 2 / 2 =
      ((-(s ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [left] at h
  rw [h, right, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

private theorem sum_one_sub_exp_le (K : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    2 / π * ∑ k ∈ range K, (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      h * √(2 / π) := by
  have cosines (s : ℝ) : Integrable (fun x : ℝ => cos (s * x)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => abs_cos_le_one _)
  have terms (k : ℕ) : Integrable (fun x : ℝ => cosTerm k (h * x)) (gaussianReal 0 1) := by
    simp only [cosTerm, ← mul_assoc]
    exact ((integrable_const _).sub (cosines _)).div_const _
  have mean (k : ℕ) : ∫ x, cosTerm k (h * x) ∂gaussianReal 0 1 =
      (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [cosTerm, ← mul_assoc]
    rw [integral_div, integral_sub (integrable_const _) (cosines _), integral_cos_gaussianReal]
    simp
  have size : ∫ x, |h * x| ∂gaussianReal 0 1 = h * √(2 / π) := by
    have (x : ℝ) : |h * x| = h * |x| := by rw [abs_mul, abs_of_nonneg hh]
    simp only [this]
    rw [integral_const_mul, integral_abs_gaussianReal_zero]
    simp
  have linear : Integrable (fun x : ℝ => |h * x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul h).abs
  calc _ = ∫ x, cosSum K (h * x) ∂gaussianReal 0 1 := by
        simp only [cosSum]
        rw [integral_const_mul, integral_finsetSum _ fun k _ => terms k]
        simp only [mean]
    _ ≤ ∫ x, |h * x| ∂gaussianReal 0 1 :=
        integral_mono ((integrable_finsetSum _ fun k _ => terms k).const_mul _) linear
          fun x => cosSum_le_abs K (h * x)
    _ = h * √(2 / π) := size

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The mean absolute value -/

omit [Fintype ι] [DecidableEq ι] in
private theorem one_sub_sum_le_prod (s : Finset ι) {a : ι → ℝ}
    (h : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 : ∏ j ∈ s, (1 - a j) ≤ 1 := Finset.prod_le_one₀
      (fun j hj => sub_nonneg.2 (h j (Finset.mem_insert_of_mem hj)).2)
      fun j hj => by linarith [(h j (Finset.mem_insert_of_mem hj)).1]
    nlinarith [h1.1, h1.2]

omit [DecidableEq ι] in
private theorem exp_mul_le_prod_cos {c : ι → ℝ} (hc : ∀ i, |c i| ≤ π / 2) :
    exp (-((∑ i, c i ^ 2) / 2)) * (1 - (∑ i, c i ^ 4) / 4) ≤ ∏ i, cos (c i) := by
  by_cases all : ∀ i, c i ^ 2 ≤ 2
  · have small (i : ι) : c i ^ 4 / 4 ≤ 1 := by nlinarith [all i, sq_nonneg (c i)]
    have one (i : ι) : exp (-(c i ^ 2 / 2)) * (1 - c i ^ 4 / 4) ≤ cos (c i) := by
      have h1 : 1 - c i ^ 2 / 2 ≤ cos (c i) := one_sub_sq_div_two_le_cos
      have h2 : exp (-(c i ^ 2 / 2)) * (1 + c i ^ 2 / 2) ≤ 1 := by
        rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
        exact add_one_le_exp _
      calc _ = exp (-(c i ^ 2 / 2)) * (1 + c i ^ 2 / 2) * (1 - c i ^ 2 / 2) := by ring
        _ ≤ 1 * (1 - c i ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 (by linarith [all i])
        _ ≤ cos (c i) := by linarith
    calc _ = (∏ i, exp (-(c i ^ 2 / 2))) * (1 - ∑ i, c i ^ 4 / 4) := by
          rw [← exp_sum, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_div]
      _ ≤ (∏ i, exp (-(c i ^ 2 / 2))) * ∏ i, (1 - c i ^ 4 / 4) :=
          mul_le_mul_of_nonneg_left
            (one_sub_sum_le_prod univ fun i _ => ⟨by positivity, small i⟩)
            (Finset.prod_nonneg fun i _ => (exp_pos _).le)
      _ = ∏ i, exp (-(c i ^ 2 / 2)) * (1 - c i ^ 4 / 4) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i, cos (c i) := Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (exp_pos _).le (sub_nonneg.2 (small i))) fun i _ => one i
  · push Not at all
    obtain ⟨i, hi⟩ := all
    have big : c i ^ 4 ≤ ∑ i, c i ^ 4 :=
      Finset.single_le_sum (f := fun i => c i ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)
    have : 4 < c i ^ 4 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)).trans
      (Finset.prod_nonneg fun j _ => cos_nonneg_of_mem_Icc (abs_le.1 (hc j)))

private theorem abs_sign_sum_le_of_unit {c : ι → ℝ} (one : ∑ i, c i ^ 2 = 1) {η : ℝ} (hη : 0 < η)
    (hc : ∀ i, |c i| ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => |∑ i, c i * boolSign (u i)|) ≤
      √(2 / π) + η := by
  have pos := pi_pos
  obtain ⟨K, hK⟩ := exists_nat_ge (100 / η ^ 2)
  have K_pos : (0 : ℝ) < K := (by positivity : 0 < 100 / η ^ 2).trans_le hK
  have K_pos' : 0 < K := by exact_mod_cast K_pos
  obtain ⟨h, hh⟩ : ∃ h, h = π / (2 * η * K) := ⟨_, rfl⟩
  have h_pos : 0 < h := by rw [hh]; positivity
  have length : K * h * η = π / 2 := by rw [hh]; field_simp
  let S (u : ι → Bool) : ℝ := ∑ i, c i * boolSign (u i)
  let p := uniformVec (ι → Bool)
  have law : IsProbVec p := isProbVec_uniformVec
  -- the mean of one term
  have term (k : ℕ) (hk : k ∈ range K) : expectation p (fun u => cosTerm k (h * S u)) ≤
      (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 +
        exp (-1) * h ^ 2 * η ^ 2 / 2 := by
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have n_pos : 0 < n := by rw [hn]; positivity
    have n_le : n ≤ K := by rw [hn]; exact_mod_cast Finset.mem_range.1 hk
    have cosine : expectation p (fun u => cos (n * (h * S u))) = ∏ i, cos (n * h * c i) := by
      rw [← expectation_uniformVec_cos_sign_sum]
      refine congrArg _ (funext fun u => congrArg cos ?_)
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have mean : expectation p (fun u => cosTerm k (h * S u)) =
        (1 - ∏ i, cos (n * h * c i)) / n ^ 2 := by
      simp only [cosTerm, ← hn, div_eq_mul_inv]
      rw [expectation_mul_const, expectation_sub, cosine,
        expectation_const_of_sum law.sum_eq_one]
    have bound := exp_mul_le_prod_cos (c := fun i => n * h * c i) fun i => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < n * h), ← length]
      exact mul_le_mul (mul_le_mul_of_nonneg_right n_le h_pos.le) (hc i) (abs_nonneg _)
        (by positivity)
    have squares : ∑ i, (n * h * c i) ^ 2 = (n * h) ^ 2 := by
      simp only [mul_pow _ (c _), ← Finset.mul_sum, one, mul_one]
    have fourth : ∑ i, (n * h * c i) ^ 4 ≤ (n * h) ^ 4 * η ^ 2 := by
      calc _ = (n * h) ^ 4 * ∑ i, c i ^ 2 * c i ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (n * h) ^ 4 * ∑ i, η ^ 2 * c i ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hc i)).1 (abs_le.1 (hc i)).2)
              (sq_nonneg _)
        _ = (n * h) ^ 4 * η ^ 2 := by rw [← Finset.mul_sum, one, mul_one]
    rw [squares] at bound
    have decay : (n * h) ^ 2 / 2 * exp (-((n * h) ^ 2 / 2)) ≤ exp (-1) := by
      have := add_one_le_exp ((n * h) ^ 2 / 2 - 1)
      rw [sub_add_cancel] at this
      calc _ ≤ exp ((n * h) ^ 2 / 2 - 1) * exp (-((n * h) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = exp (-1) := by rw [← exp_add]; ring_nf
    rw [mean, ← hn, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have e_pos := exp_pos (-((n * h) ^ 2 / 2))
    have h1 : exp (-((n * h) ^ 2 / 2)) * ((∑ i, (n * h * c i) ^ 4) / 4) ≤
        exp (-1) * ((n * h) ^ 2 * η ^ 2 / 2) := by
      calc _ ≤ exp (-((n * h) ^ 2 / 2)) * ((n * h) ^ 4 * η ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) e_pos.le
        _ = (n * h) ^ 2 / 2 * exp (-((n * h) ^ 2 / 2)) * ((n * h) ^ 2 * η ^ 2 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right decay (by positivity)
    have h2 : exp (-1) * h ^ 2 * η ^ 2 / 2 * n ^ 2 = exp (-1) * ((n * h) ^ 2 * η ^ 2 / 2) := by
      ring
    linarith
  -- the mean of all terms
  have cosines : expectation p (fun u => cosSum K (h * S u)) ≤
      h * √(2 / π) + h * (exp (-1) * η / 2) := by
    calc _ = 2 / π * ∑ k ∈ range K, expectation p (fun u => cosTerm k (h * S u)) := by
          simp only [cosSum]
          rw [expectation_const_mul, expectation_sum]
      _ ≤ 2 / π * ∑ k ∈ range K, ((1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) /
            ((k + 1 : ℕ) : ℝ) ^ 2 + exp (-1) * h ^ 2 * η ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum term) (by positivity)
      _ = 2 / π * ∑ k ∈ range K, (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) /
            ((k + 1 : ℕ) : ℝ) ^ 2 + 2 / π * (K * h * η) * (h * (exp (-1) * η / 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have : 2 / π * (K * h * η) = 1 := by rw [length]; field_simp
          rw [this, one_mul]
          exact add_le_add_left (sum_one_sub_exp_le K h_pos.le) _
  have square : expectation p (fun u => S u ^ 2) = 1 := by
    rw [← one]
    exact expectation_uniformVec_sign_sum_sq c
  have scaled : h * expectation p (fun u => |S u|) ≤
      h * √(2 / π) + h * (exp (-1) * η / 2) + 4 / (π * K) + h ^ 2 / (2 * π) := by
    calc _ = expectation p (fun u => |h * S u|) := by
          rw [← expectation_const_mul]
          exact congrArg _ (funext fun u => by rw [abs_mul, abs_of_pos h_pos])
      _ ≤ expectation p (fun u => cosSum K (h * S u) + 4 / (π * K) + h ^ 2 / (2 * π) * S u ^ 2) :=
          expectation_mono law.nonneg fun u => (abs_le_cosSum K_pos' _).trans (le_of_eq (by ring))
      _ = expectation p (fun u => cosSum K (h * S u)) + 4 / (π * K) + h ^ 2 / (2 * π) := by
          rw [expectation_add, expectation_add, expectation_const_mul, square,
            expectation_const_of_sum law.sum_eq_one, mul_one]
      _ ≤ _ := by linarith
  -- the remaining terms are small multiples of `h * η`
  have tail : 4 / (π * K) = h * (8 / π ^ 2 * η) := by rw [hh]; field_simp; ring
  have rest : h ^ 2 / (2 * π) ≤ h * (η / 400) := by
    have : 100 ≤ K * η ^ 2 := (div_le_iff₀ (by positivity)).1 hK
    have : h / (2 * π) ≤ η / 400 := by
      rw [hh, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc h ^ 2 / (2 * π) = h * (h / (2 * π)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h_pos.le
  have e_small : exp (-1) ≤ 0.368 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have pi_large : 8 / π ^ 2 ≤ 0.812 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_d2]
  have total : h * expectation p (fun u => |S u|) ≤ h * (√(2 / π) + η) := by
    have : exp (-1) * η / 2 + 8 / π ^ 2 * η + η / 400 ≤ η := by nlinarith
    calc _ ≤ h * (√(2 / π) + (exp (-1) * η / 2 + 8 / π ^ 2 * η + η / 400)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_pos.le
  exact le_of_mul_le_mul_left total h_pos

/-- **The mean absolute value of a sum with random signs.** It is at most the value for a normal
variable with the same variance plus the largest of the numbers. -/
theorem expectation_uniformVec_abs_sign_sum_le (c : ι → ℝ) {η : ℝ} (h0 : 0 ≤ η)
    (hc : ∀ i, |c i| ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => |∑ i, c i * boolSign (u i)|) ≤
      √(2 / π) * √(∑ i, c i ^ 2) + η := by
  have nonneg : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases nonneg.eq_or_lt with zero | pos
  · have all (i : ι) : c i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 zero.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp [all, expectation, h0]
  · obtain ⟨n, hn⟩ : ∃ n, n = √(∑ i, c i ^ 2) := ⟨_, rfl⟩
    have n_pos : 0 < n := by rw [hn]; exact sqrt_pos.2 pos
    have n_sq : n ^ 2 = ∑ i, c i ^ 2 := by rw [hn]; exact sq_sqrt nonneg
    have η_pos : 0 < η := by
      refine h0.lt_of_ne fun zero => pos.ne' ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hc i
      rw [← zero, abs_nonpos_iff] at this
      simp [this]
    have unit : ∑ i, (c i / n) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      rw [n_sq, div_self pos.ne']
    have h := abs_sign_sum_le_of_unit unit (η := η / n) (by positivity) fun i => by
      rw [abs_div, abs_of_pos n_pos]
      exact div_le_div_of_nonneg_right (hc i) n_pos.le
    have same (u : ι → Bool) : |∑ i, c i * boolSign (u i)| =
        n * |∑ i, c i / n * boolSign (u i)| := by
      rw [← abs_of_pos n_pos, ← abs_mul, abs_of_pos n_pos, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by field_simp)
    simp only [same]
    rw [expectation_const_mul, ← hn]
    calc _ ≤ n * (√(2 / π) + η / n) := mul_le_mul_of_nonneg_left h n_pos.le
      _ = _ := by field_simp

end WeightedMeans.Foundations.Probability
