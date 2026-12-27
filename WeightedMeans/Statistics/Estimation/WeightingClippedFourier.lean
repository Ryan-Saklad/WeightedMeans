module

public import WeightedMeans.Statistics.Estimation.WeightingClippedStatement
public import WeightedMeans.Statistics.Estimation.WeightingSharp
import WeightedMeans.Foundations.Probability.Bernoulli
import WeightedMeans.Foundations.Probability.DrawnBy
import WeightedMeans.Foundations.Probability.UniformLaws
import WeightedMeans.Foundations.Decision.ExpectationRules
import Mathlib.Tactic

@[expose] public noncomputable section

/-! # Clipping first-level coefficients by independent sign noise

The ordinary Boolean noise operator with a separate attenuation in
each coordinate preserves the range of a bounded population. We use
it to isolate precisely the extra Fourier input for the finite example:
the special case of Ky and Dang at p = 1/3, expressed by
`LevelOneHalfCap`. All smoothing and transfer steps are independent
of that inequality.
-/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Choice

variable {r : ℕ}

private def signTranslate (z : Fin r → Bool) : (Fin r → Bool) ≃ (Fin r → Bool) where
  toFun u i := u i == z i
  invFun u i := u i == z i
  left_inv u := by
    funext i
    change ((u i == z i) == z i) = u i
    cases u i <;> cases z i <;> rfl
  right_inv u := by
    funext i
    change ((u i == z i) == z i) = u i
    cases u i <;> cases z i <;> rfl

private theorem imbalance_translate (x : (Fin r → Bool) → ℝ) (z : Fin r → Bool) (i : Fin r) :
    imbalance (fun u => x (signTranslate z u)) i = imbalance x i * boolSign (z i) := by
  let e := signTranslate z
  have h : ∀ u, signTranslate z (signTranslate z u) = u := e.left_inv
  rw [imbalance, ← expectation_uniformVec_comp_equiv e]
  simp only [e, Function.comp_def, h]
  rw [imbalance, ← expectation_mul_const]
  refine congrArg _ (funext fun u => ?_)
  change x u * boolSign (u i == z i) = _
  rw [boolSign_beq, mul_assoc]

/-- Simultaneously multiply each first-level coefficient by a prescribed
factor in [-1,1], without increasing the uniform bound. -/
theorem exists_imbalance_attenuation {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1)
    {d : Fin r → ℝ} (hd : ∀ i, |d i| ≤ 1) :
    ∃ y : (Fin r → Bool) → ℝ, (∀ u, |y u| ≤ 1) ∧
      ∀ i, imbalance y i = imbalance x i * d i := by
  let p (i : Fin r) := bernoulliVec ((1 + d i) / 2)
  have hp (i : Fin r) : IsProbVec (p i) := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hd i)
    exact isProbVec_bernoulliVec (by linarith) (by linarith)
  have hw := isProbVec_tensor hp
  have he (i : Fin r) : expectation (tensor p) (fun z => boolSign (z i)) = d i := by
    rw [expectation_eval_tensor («π» := p) (fun j => (hp j).sum_eq_one) i boolSign]
    simp [expectation, p, bernoulliVec, boolSign]
    ring
  refine ⟨fun u => expectation (tensor p) (fun z => x (signTranslate z u)), fun u => ?_,
    fun i => ?_⟩
  · refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← expectation_const_of_sum hw.sum_eq_one (-1)]
      exact expectation_mono hw.nonneg fun z => (abs_le.mp (hx _)).1
    · rw [← expectation_const_of_sum hw.sum_eq_one 1]
      exact expectation_mono hw.nonneg fun z => (abs_le.mp (hx _)).2
  · calc
      _ = expectation (tensor p) (fun z => imbalance (fun u => x (signTranslate z u)) i) := by
        simp only [imbalance, ← expectation_mul_const]
        exact expectation_comm _ _ _
      _ = _ := by simp_rw [imbalance_translate, expectation_const_mul, he]

private theorem attenuation_exists (e : ℝ) :
    ∃ d : ℝ, |d| ≤ 1 ∧ |e * d| ≤ 1 / 2 ∧ (e * d) ^ 2 = min (e ^ 2) (1 / 4) := by
  rcases le_total |e| (1 / 2) with h | h
  · refine ⟨1, by simp, by simpa using h, ?_⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg e) h 2
    rw [sq_abs] at hsq
    rw [mul_one, min_eq_left (by linarith)]
  · have hp : 0 < |e| := by linarith
    have hh : |e * (1 / 2 / |e|)| = 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / 2 / |e|), mul_div_cancel₀ _ hp.ne']
    refine ⟨1 / 2 / |e|, ?_, hh.le, ?_⟩
    · rw [abs_of_pos (by positivity : 0 < 1 / 2 / |e|)]
      exact (div_le_one hp).mpr h
    · have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h 2
      rw [sq_abs] at hsq
      rw [← sq_abs, hh, min_eq_right (by linarith)]
      norm_num

/-- Clipping imbalances at one half reduces to the first-level cap
on genuinely bounded cube functions. -/
theorem LevelOneHalfCap.clipped {x : (Fin r → Bool) → ℝ} (hc : LevelOneHalfCap r)
    (hx : ∀ u, |x u| ≤ 1) :
    (∑ i, min (imbalance x i ^ 2) (1 / 4)) ≤ 3 / 4 := by
  choose d hd hhalf heq using fun i => attenuation_exists (imbalance x i)
  obtain ⟨y, hy, he⟩ := exists_imbalance_attenuation hx hd
  have h : ∀ i, |imbalance y i| ≤ 1 / 2 := by simp_rw [he]; exact hhalf
  have hh : (∑ i, imbalance y i ^ 2) ≤ 3 / 4 := hc y hy h
  simpa only [he, heq] using hh

end WeightedMeans.Statistics.Estimation
