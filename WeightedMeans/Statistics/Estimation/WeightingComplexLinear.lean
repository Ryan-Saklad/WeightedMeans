module

public import WeightedMeans.Statistics.Estimation.WeightingComplexFourierStatement
public import WeightedMeans.Foundations.Probability.SignSumsCore
public import WeightedMeans.Foundations.Decision.UniformExpectation
public import WeightedMeans.Foundations.Decision.ExpectationRules
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic

@[expose] public section

/-! # Two tests for a complex linear estimator

The design is the fourth-root Fourier example of the weighted-means manuscript,
Appendix D. The dictator test measures performance on the requested character.
An independent-sign population measures the squared norm of the residual coefficient
vector, after summing the weights of all repeated occurrences of each coordinate.
On the unobserved coordinates the residual is fixed. Comparing the two tests
bounds its unavoidable contribution for every law on the draws.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open Finset Real
open WeightedMeans.Foundations.Choice WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped ComplexConjugate

variable {r m : ℕ}

@[simp] theorem card_cube (r : ℕ) : Fintype.card (Cube r) = 4 ^ r := by
  simp [Cube, Fintype.card_prod, mul_comm r, pow_mul]

theorem norm_letter (u : Cube r) (j : Fin r) : ‖letter u j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  unfold letter
  cases u (j, false) <;> cases u (j, true) <;> norm_num

theorem coefficient_mul_letter (j : Fin r) (u : Cube r) :
    coefficient j u * letter u j = (uniformVec (Cube r) u : ℂ) := by
  rw [coefficient, mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_letter]
  simp

/-- Aggregate all weights attached to a unit, then subtract its target coefficient. -/
def residual (ω : Draw r m) (w : Fin m → ℂ) (u : Cube r) : ℂ :=
  (∑ l, if ω.2 l = u then w l else 0) - coefficient ω.1 u

theorem weighting_risk (p : Draw r m → ℝ) (w : Draw r m → Fin m → ℂ) (x : Cube r → ℂ) :
    risk p (complexWeighting w) x =
      expectation p fun ω => ‖∑ u, residual ω (w ω) u * x u‖ ^ 2 := by
  unfold risk complexSamplingError complexWeighting
  refine congrArg _ (funext fun ω => ?_)
  simp only [residual, sub_mul, sum_sub_distrib, sum_mul, ite_mul, zero_mul]
  rw [sum_comm (s := univ) (t := univ)]
  simp

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

/-- The independent-sign test keeps the energy of both real and imaginary parts. -/
theorem sign_test {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) :
    expectation (uniformVec (ι → Bool)) (fun s =>
      ‖∑ u, v u * ((boolSign (s u) : ℝ) : ℂ)‖ ^ 2) = ∑ u, ‖v u‖ ^ 2 := by
  simp only [norm_sq, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    expectation_add, expectation_uniformVec_sign_sum_sq, sum_add_distrib]

/-- The mass lost outside the distinct observed coordinates appears as the difference
between the full and restricted inner products with the requested character. -/
private theorem lost_mass (room : m ≤ 4 ^ r) (ω : Draw r m) (w : Fin m → ℂ) :
    1 - (m : ℝ) / 4 ^ r ≤
      ‖∑ u, residual ω w u * letter u ω.1‖ +
      ‖∑ u ∈ univ.image ω.2, residual ω w u * letter u ω.1‖ := by
  let s := univ.image ω.2
  let f := fun u => residual ω w u * letter u ω.1
  have hoff (u : Cube r) (hu : u ∈ sᶜ) :
      f u = -((1 / (4 : ℝ) ^ r : ℝ) : ℂ) := by
    have hne (l : Fin m) : ω.2 l ≠ u :=
      fun h => mem_compl.1 hu (mem_image.2 ⟨l, mem_univ _, h⟩)
    simp [f, residual, hne, coefficient_mul_letter, uniformVec, mul_comm r, pow_mul]
  have hout : (∑ u ∈ sᶜ, f u) = -(((sᶜ.card : ℝ) / 4 ^ r : ℝ) : ℂ) := by
    rw [sum_congr rfl hoff, sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hsm : s.card ≤ m := card_image_le.trans_eq (by simp)
  have hc : (4 : ℝ) ^ r - m ≤ (sᶜ.card : ℝ) := by
    have hN : (m : ℝ) ≤ (4 : ℝ) ^ r := by exact_mod_cast room
    have hsm' : (s.card : ℝ) ≤ m := by exact_mod_cast hsm
    rw [card_compl, card_cube, Nat.cast_sub (hsm.trans room)]
    push_cast
    linarith
  calc
    1 - (m : ℝ) / 4 ^ r = ((4 : ℝ) ^ r - m) / 4 ^ r := by field_simp
    _ ≤ (sᶜ.card : ℝ) / 4 ^ r := div_le_div_of_nonneg_right hc (by positivity)
    _ = ‖∑ u ∈ sᶜ, f u‖ := by
      rw [hout, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ = ‖(∑ u, f u) - ∑ u ∈ s, f u‖ := by rw [← sum_add_sum_compl s f, add_sub_cancel_left]
    _ ≤ _ := norm_sub_le _ _

private theorem restricted_energy (ω : Draw r m) (v : Cube r → ℂ) :
    ‖∑ u ∈ univ.image ω.2, v u * letter u ω.1‖ ^ 2 ≤
      (m : ℝ) * ∑ u, ‖v u‖ ^ 2 := by
  let s := univ.image ω.2
  have hsm : s.card ≤ m := card_image_le.trans_eq (by simp)
  have hle : ‖∑ u ∈ s, v u * letter u ω.1‖ ≤ ∑ u ∈ s, ‖v u‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_letter]
  calc
    _ ≤ (∑ u ∈ s, ‖v u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle _
    _ ≤ s.card * ∑ u ∈ s, ‖v u‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := mul_le_mul (by exact_mod_cast hsm)
      (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

private theorem weighted_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    (a * x + b * y) ^ 2 ≤ (a + b) * (a * x ^ 2 + b * y ^ 2) := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private theorem draw_lower (hr : 0 < r) (room : m ≤ 4 ^ r) (ω : Draw r m) (w : Fin m → ℂ) :
    (1 - (m : ℝ) / 4 ^ r) ^ 2 ≤
      (√r + √m) * (√r * (‖∑ u, residual ω w u * letter u ω.1‖ ^ 2 / r) +
        √m * ∑ u, ‖residual ω w u‖ ^ 2) := by
  let v := residual ω w
  let D := ‖∑ u, v u * letter u ω.1‖ ^ 2 / (r : ℝ)
  let E := ∑ u, ‖v u‖ ^ 2
  have hd : 0 ≤ D := by unfold D; positivity
  have he : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hu : ‖∑ u, v u * letter u ω.1‖ ≤ √r * √D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt hd]
    unfold D
    exact le_of_eq (by field_simp)
  have hv : ‖∑ u ∈ univ.image ω.2, v u * letter u ω.1‖ ≤ √m * √E := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt he]
    exact restricted_energy ω v
  have h0 : 0 ≤ 1 - (m : ℝ) / 4 ^ r := sub_nonneg.2
    ((div_le_one (by positivity)).2 (by exact_mod_cast room))
  refine (pow_le_pow_left₀ h0 ((lost_mass room ω w).trans (add_le_add hu hv)) 2).trans ?_
  have h := weighted_square (sqrt_nonneg (r : ℝ)) (sqrt_nonneg (m : ℝ)) √D √E
  rw [sq_sqrt hd, sq_sqrt he] at h
  exact h

/-- Even arbitrary sampling locations cannot improve the lower bound. The two tests
use unit-modulus populations and require no assumption that the sample is distinct. -/
theorem linearLower : LinearLower := by
  intro r m hr room p hp w
  have hR : (0 : ℝ) < r := by positivity
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let L := (1 - (m : ℝ) / 4 ^ r) ^ 2 / (√r + √m) ^ 2
  by_contra! small
  let v (ω : Draw r m) := residual ω (w ω)
  have hsign : expectation p (fun ω => ∑ u, ‖v ω u‖ ^ 2) ≤ L := by
    calc
      _ = expectation p (fun ω => expectation (uniformVec (Cube r → Bool)) fun s =>
          ‖∑ u, v ω u * ((boolSign (s u) : ℝ) : ℂ)‖ ^ 2) := by simp only [sign_test]
      _ = expectation (uniformVec (Cube r → Bool)) fun s =>
          expectation p fun ω => ‖∑ u, v ω u * ((boolSign (s u) : ℝ) : ℂ)‖ ^ 2 :=
        expectation_comm _ _ _
      _ ≤ expectation (uniformVec (Cube r → Bool)) fun _ => L := by
        refine expectation_mono isProbVec_uniformVec.nonneg fun s => ?_
        have h := small (fun u => ((boolSign (s u) : ℝ) : ℂ))
          (fun u => by cases s u <;> simp)
        rw [weighting_risk] at h
        exact h.le
      _ = L := expectation_const_of_sum isProbVec_uniformVec.sum_eq_one L
  have hdict :
      expectation p (fun ω => ‖∑ u, v ω u * letter u ω.1‖ ^ 2 / r) < L := by
    calc
      _ ≤ expectation p (fun ω => expectation (uniformVec (Fin r)) fun j =>
          ‖∑ u, v ω u * letter u j‖ ^ 2) := by
        refine expectation_mono hp.nonneg fun ω => ?_
        rw [expectation_uniformVec_fin]
        exact div_le_div_of_nonneg_right (single_le_sum
          (f := fun j => ‖∑ u, v ω u * letter u j‖ ^ 2) (fun _ _ => sq_nonneg _)
          (mem_univ ω.1)) hR.le
      _ = expectation (uniformVec (Fin r)) fun j => expectation p fun ω =>
          ‖∑ u, v ω u * letter u j‖ ^ 2 := expectation_comm _ _ _
      _ < L := by
        rw [expectation_uniformVec_fin, div_lt_iff₀ hR]
        have h (j : Fin r) : expectation p (fun ω => ‖∑ u, v ω u * letter u j‖ ^ 2) < L := by
          have hj := small (fun u => letter u j) (fun u => norm_letter u j)
          rw [weighting_risk] at hj
          exact hj
        exact (sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)).trans_eq
          (by simp [mul_comm])
  have hmean : (1 - (m : ℝ) / 4 ^ r) ^ 2 ≤
      (√r + √m) * (√r * expectation p (fun ω => ‖∑ u, v ω u * letter u ω.1‖ ^ 2 / r) +
        √m * expectation p (fun ω => ∑ u, ‖v ω u‖ ^ 2)) := by
    rw [← expectation_const_mul, ← expectation_const_mul, ← expectation_add,
      ← expectation_const_mul]
    calc
      _ = expectation p fun _ => (1 - (m : ℝ) / 4 ^ r) ^ 2 :=
        (expectation_const_of_sum hp.sum_eq_one _).symm
      _ ≤ _ := expectation_mono hp.nonneg (fun ω => draw_lower hr room ω (w ω))
  have hstrict := add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hdict (sqrt_pos.2 hR))
    (mul_le_mul_of_nonneg_left hsign (sqrt_nonneg (m : ℝ)))
  have hbad := hmean.trans_lt (mul_lt_mul_of_pos_left hstrict (by positivity))
  have hL : (√r + √m) * (√r * L + √m * L) = (1 - (m : ℝ) / 4 ^ r) ^ 2 := by
    have hpos : 0 < √r + √m := by positivity
    unfold L
    field_simp
  exact hbad.ne hL.symm

end WeightedMeans.Statistics.Estimation.ComplexFourier
