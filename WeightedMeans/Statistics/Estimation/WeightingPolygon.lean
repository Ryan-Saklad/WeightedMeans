module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

@[expose] public section

/-! # An even regular polygon from signs of real projections

For half a turn of equally spaced unit vectors, the signs of their dot products
with any point change at most once. The normalized signed sum is therefore a
unit vector, even at the origin. The two columns of the direction matrix are
orthogonal with equal squared length.

The polygon and its Gaussian correlation constant are the even case of the
roots-of-unity rounding of So, Zhang and Ye, *On approximating complex
quadratic optimization problems via semidefinite programming* (2007),
Lemma 2 and Theorem 1. Using real signs gives a finite measurable
representation well suited to arbitrary estimators.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Real Finset Filter
open scoped Topology

/-- The two real coordinates, in the order real then imaginary. -/
def complexPart (z : ℂ) (d : Bool) : ℝ := if d then z.im else z.re

/-- The real projection onto the direction `u`. -/
def planeProjection (u : ℂ) (x : Bool → ℝ) : ℝ := u.re * x false + u.im * x true

/-- The angle step is half a turn divided by `n`. -/
def polygonRoot (n : ℕ) : ℂ := Complex.exp (↑(π / n) * Complex.I)

/-- The length of a half chord of the regular polygon with `2 * n` vertices. -/
def polygonScale (n : ℕ) : ℝ := Real.sin (π / n / 2)

/-- The phase determined by the signs of the projections. Zero has positive sign. -/
def polygonPhase (n : ℕ) (x : Bool → ℝ) : ℂ :=
  ↑(polygonScale n) * ∑ k ∈ range n, polygonRoot n ^ k *
    ↑(if 0 ≤ planeProjection (polygonRoot n ^ k) x then (1 : ℝ) else -1)

/-- The correlation with one coordinate after rounding a standard circular Gaussian. -/
def polygonFactor (n : ℕ) : ℝ := n * polygonScale n / √π

namespace Polygon

variable {n : ℕ}

theorem norm_pow (n k : ℕ) : ‖polygonRoot n ^ k‖ = 1 := by
  rw [_root_.norm_pow, polygonRoot, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem pow_eq (n k : ℕ) :
    polygonRoot n ^ k = Complex.exp (↑((k : ℝ) * (π / n)) * Complex.I) := by
  rw [polygonRoot, ← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

theorem pow_self (hn : 0 < n) : polygonRoot n ^ n = -1 := by
  rw [pow_eq, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Complex.exp_pi_mul_I]

private theorem angle_lt {k : ℕ} (hk : k < n) : (k : ℝ) * (π / n) < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hk
  rw [← mul_div_assoc, div_lt_iff₀ hn, mul_comm π]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hk) pi_pos

private theorem im_nonneg {k : ℕ} (hk : k < n) : 0 ≤ (polygonRoot n ^ k).im := by
  rw [pow_eq, Complex.exp_ofReal_mul_I_im]
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (angle_lt hk).le

private theorem im_pos {k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    0 < (polygonRoot n ^ k).im := by
  have hn := hk0.trans hk
  rw [pow_eq, Complex.exp_ofReal_mul_I_im]
  exact sin_pos_of_pos_of_lt_pi (by positivity) (angle_lt hk)

private theorem det_pos {k l : ℕ} (hkl : k < l) (hl : l < n) :
    0 < (polygonRoot n ^ l).im * (polygonRoot n ^ k).re -
      (polygonRoot n ^ k).im * (polygonRoot n ^ l).re := by
  rw [pow_eq, pow_eq, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, mul_comm (Real.sin ((k : ℝ) * _)),
    ← Real.sin_sub]
  have hn : 0 < n := by omega
  exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mul_lt_mul_of_pos_right
    (by exact_mod_cast hkl) (by positivity))) (lt_of_le_of_lt
      (sub_le_self _ (by positivity)) (angle_lt hl))

private theorem initial_segment {P : ℕ → Prop}
    (mono : ∀ k l, k < l → l < n → P l → P k) :
    ∃ r ≤ n, ∀ k < n, P k ↔ k < r := by
  classical
  have ex : ∃ k, n ≤ k ∨ ¬ P k := ⟨n, Or.inl le_rfl⟩
  refine ⟨Nat.find ex, Nat.find_min' ex (Or.inl le_rfl), fun k hk => ⟨fun h => ?_, fun t => ?_⟩⟩
  · by_contra! he
    rcases Nat.find_spec ex with he' | he'
    · omega
    rcases he.eq_or_lt with rfl | hl
    · exact he' h
    · exact he' (mono _ _ hl hk h)
  · exact of_not_not fun a => Nat.find_min ex t (Or.inr a)

private theorem signs (x : Bool → ℝ) :
    ∃ r ≤ n, ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ k < n,
      ↑(if 0 ≤ planeProjection (polygonRoot n ^ k) x then (1 : ℝ) else -1) =
      if k < r then a else -a := by
  let p (k : ℕ) := planeProjection (polygonRoot n ^ k) x
  have det (k l : ℕ) :
      (polygonRoot n ^ l).im * p k - (polygonRoot n ^ k).im * p l =
        ((polygonRoot n ^ l).im * (polygonRoot n ^ k).re -
          (polygonRoot n ^ k).im * (polygonRoot n ^ l).re) * x false := by
    unfold p planeProjection
    ring
  rcases le_or_gt 0 (x false) with hx | hx
  · obtain ⟨r, hr, cut⟩ := initial_segment (n := n) (P := fun k => 0 ≤ p k) <| by
      intro k l hkl hl hpl
      by_contra! hpk
      have contra := mul_nonneg (det_pos hkl hl).le hx
      rw [← det] at contra
      exact (not_lt_of_ge contra) (sub_neg.mpr ((mul_neg_of_pos_of_neg
        (im_pos (by omega) hl) hpk).trans_le (mul_nonneg (im_nonneg (hkl.trans hl)) hpl)))
    refine ⟨r, hr, 1, norm_one, fun k hk => ?_⟩
    simp only [← cut k hk]
    by_cases h : 0 ≤ planeProjection (polygonRoot n ^ k) x <;> simp [p, h]
  · obtain ⟨r, hr, cut⟩ := initial_segment (n := n) (P := fun k => ¬ 0 ≤ p k) <| by
      intro k l hkl hl hpl hpk
      have contra := mul_neg_of_pos_of_neg (det_pos hkl hl) hx
      rw [← det] at contra
      exact (not_lt_of_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (im_nonneg (hkl.trans hl)) (lt_of_not_ge hpl).le).trans
          (mul_nonneg (im_nonneg hl) hpk)))) contra
    refine ⟨r, hr, -1, by simp, fun k hk => ?_⟩
    simp only [← cut k hk]
    by_cases h : 0 ≤ planeProjection (polygonRoot n ^ k) x <;> simp [p, h]

theorem scale_nonneg (hn : 0 < n) : 0 ≤ polygonScale n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact sin_nonneg_of_nonneg_of_le_pi (by positivity)
    ((half_le_self (by positivity : 0 ≤ π / n)).trans (div_le_self pi_pos.le h))

theorem chord (hn : 0 < n) : ‖polygonRoot n - 1‖ = 2 * polygonScale n := by
  rw [polygonRoot, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    ← polygonScale, abs_of_nonneg (mul_nonneg zero_le_two (scale_nonneg hn))]

end Polygon

open Polygon in
theorem norm_polygonPhase {n : ℕ} (hn : 0 < n) (x : Bool → ℝ) :
    ‖polygonPhase n x‖ = 1 := by
  obtain ⟨r, hr, a, ha, sign⟩ := Polygon.signs (n := n) x
  let s (k : ℕ) : ℂ := ↑(if 0 ≤ planeProjection (polygonRoot n ^ k) x then (1 : ℝ) else -1)
  have split : (∑ k ∈ range n, polygonRoot n ^ k * s k) =
      ((∑ k ∈ range r, polygonRoot n ^ k) - ∑ k ∈ Ico r n, polygonRoot n ^ k) * a := by
    rw [← sum_range_add_sum_Ico _ hr, sub_mul, sum_mul, sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · exact sum_congr rfl fun k hk => by rw [show s k = _ from sign k ((mem_range.mp hk).trans_le hr),
        ite_eq_left (mem_range.mp hk)]
    · exact sum_congr rfl fun k hk => by rw [show s k = _ from sign k (mem_Ico.mp hk).2,
        ite_eq_right (not_lt.mpr (mem_Ico.mp hk).1), mul_neg]
  have key : (∑ k ∈ range n, polygonRoot n ^ k * s k) * (polygonRoot n - 1) =
      2 * polygonRoot n ^ r * a := by
    rw [split, mul_right_comm, sub_mul, geom_sum_mul, geom_sum_Ico_mul _ hr, pow_self hn]
    ring
  have hk := congrArg norm key
  simp only [norm_mul, chord hn, Complex.norm_two, Polygon.norm_pow, ha] at hk
  rw [polygonPhase, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (scale_nonneg hn)]
  change polygonScale n * ‖∑ k ∈ range n, polygonRoot n ^ k * s k‖ = 1
  linarith

theorem tendsto_polygonFactor_sq :
    Tendsto (fun n => polygonFactor n ^ 2) atTop (𝓝 (π / 4)) := by
  have scale : Tendsto (fun n : ℕ => π / n / 2) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_div_atTop_nhds_zero_nat π).div_const 2
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact (show π / (n : ℝ) / 2 ≠ 0 by positivity)
  have h := ((Real.tendsto_sin_div_nhdsNE_zero.comp scale).mul_const (π / 2 / √π)).pow 2
  rw [one_mul, div_pow, div_pow, sq_sqrt pi_pos.le,
    show π ^ 2 / (2 : ℝ) ^ 2 / π = π / 4 by field_simp; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, polygonFactor, polygonScale]
  field_simp

namespace Polygon

variable {n : ℕ}

private theorem sum_sq_eq_zero (hn : 1 < n) :
    ∑ k ∈ range n, (polygonRoot n ^ k) ^ 2 = 0 := by
  have ne : polygonRoot n ^ 2 ≠ 1 := by
    have pos := im_pos (Nat.zero_lt_one) hn
    intro h
    rcases sq_eq_one_iff.mp h with e | e <;> simp [e] at pos
  apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
  simp only [zero_mul, pow_right_comm _ _ 2]
  rw [geom_sum_mul, pow_right_comm, pow_self (by omega)]
  norm_num

theorem project_sum (hn : 1 < n) (x : Bool → ℝ) (d : Bool) :
    ∑ k ∈ range n, complexPart (polygonRoot n ^ k) d *
      planeProjection (polygonRoot n ^ k) x = n / 2 * x d := by
  have h₁ := congrArg Complex.re (sum_sq_eq_zero hn)
  have h₂ := congrArg Complex.im (sum_sq_eq_zero hn)
  simp only [Complex.re_sum, Complex.im_sum, sq, Complex.mul_re, Complex.mul_im, Complex.zero_re,
    Complex.zero_im, sum_sub_distrib, sum_add_distrib,
    mul_comm (_ : ℂ).im (_ : ℂ).re] at h₁ h₂
  have h₃ : ∑ k ∈ range n, ((polygonRoot n ^ k).re * (polygonRoot n ^ k).re +
      (polygonRoot n ^ k).im * (polygonRoot n ^ k).im) = n := by
    simp_rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Polygon.norm_pow]
    simp
  rw [sum_add_distrib] at h₃
  have h₄ : ∑ k ∈ range n, (polygonRoot n ^ k).re * (polygonRoot n ^ k).im = 0 := by
    linarith
  have h₅ : ∑ k ∈ range n, (polygonRoot n ^ k).re * (polygonRoot n ^ k).re = n / 2 := by
    linarith
  have h₆ : ∑ k ∈ range n, (polygonRoot n ^ k).im * (polygonRoot n ^ k).im = n / 2 := by
    linarith
  cases d <;> simp [complexPart, planeProjection, mul_add, ← mul_assoc,
    mul_comm (_ : ℂ).im (_ : ℂ).re, sum_add_distrib, ← sum_mul, h₄, h₅, h₆]

end Polygon

end WeightedMeans.Statistics.Estimation
