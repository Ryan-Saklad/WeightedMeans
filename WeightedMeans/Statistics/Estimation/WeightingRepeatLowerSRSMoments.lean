module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerVariance
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRSStatement
import Mathlib.Tactic

@[expose] public section

/-! # Matching sampling moments and the risk of a scalar shrinkage rule

The exact variance identity yields a risk formula for any common shrinkage factor.
We use the classical finite-population adjustment in the notation of Cochran (1977),
Theorem 2.2. The equalizer calculation follows Hodges and Lehmann (1982).
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {N m : ℕ}

/-- The unshrunk sample mean is unbiased. -/
theorem sample_mean (hm : m ≤ N) (hm0 : 0 < m) (x : Fin N → ℝ) :
    expectation (uniformVec _)
      (fun ω => ∑ i : ↥(sample hm ω), 1 / (m : ℝ) * x i) = expectation (uniformVec _) x := by
  let f (i : Fin N) (ω : Equiv.Perm (Fin N)) := seen hm i ω * x i
  have obs (ω) : (∑ i : ↥(sample hm ω), 1 / (m : ℝ) * x i) =
      1 / (m : ℝ) * ∑ i, f i ω := by
    rw [sum_coe_sort (sample hm ω) (fun i => 1 / (m : ℝ) * x i), ← mul_sum]
    simp [f, seen, ite_mul]
  simp only [obs, expectation_const_mul, expectation_sum univ _ f]
  unfold f
  simp only [expectation_mul_const, seen_mean, ← mul_sum]
  rw [expectation]
  simp only [uniformVec_apply, Fintype.card_fin, ← mul_sum]
  field_simp

theorem sample_moments (hN : 1 < N) (hm : m ≤ N) (hm0 : 0 < m) :
    RepeatSamplingMoments (uniformVec _) (sample hm) m := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨sample_card hm, fun x => ⟨sample_mean hm hm0 x, ?_⟩⟩
  refine (sample_error hN hm hm0 x).trans (congrArg (((N - m : ℝ) / (m * (N - 1 : ℝ))) * ·) ?_)
  let μ := expectation (uniformVec _) x
  have eq : (∑ i, (x i - μ) ^ 2) / N =
      expectation (uniformVec _) (fun i => (x i - μ) ^ 2) := by
    simp only [expectation, uniformVec_apply, Fintype.card_fin, ← mul_sum]
    ring
  rw [eq]
  have expand (i) : (x i - μ) ^ 2 = x i ^ 2 - (2 * μ) * x i + μ ^ 2 := by ring
  simp only [expand, expectation_add, expectation_sub, expectation_const_mul,
    expectation_const_of_sum isProbVec_uniformVec.sum_eq_one]
  unfold μ
  ring

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {A : Ω → Finset (Fin N)}

/-- Shrinking the exact sample mean leaves the usual variance and squared bias terms. -/
theorem shrunk_risk (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m) (c : ℝ)
    (x : Fin N → ℝ) :
    samplingError p A (fun _ => uniformVec (Fin N)) (weighting fun _ _ => c / m) x =
      c ^ 2 * ((N - m : ℝ) / (m * (N - 1 : ℝ))) *
        (expectation (uniformVec _) (fun i => x i ^ 2) - expectation (uniformVec _) x ^ 2) +
      (1 - c) ^ 2 * expectation (uniformVec _) x ^ 2 := by
  let μ := expectation (uniformVec _) x
  let Y (ω) := ∑ i : ↥(A ω), 1 / (m : ℝ) * x i
  have eq (ω) : (∑ i : ↥(A ω), c / m * x i) = c * Y ω := by
    unfold Y
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have expand (ω) : (c * Y ω - μ) ^ 2 =
      c ^ 2 * (Y ω - μ) ^ 2 - (2 * c * (1 - c) * μ) * (Y ω - μ) +
        (1 - c) ^ 2 * μ ^ 2 := by ring
  obtain ⟨first, second⟩ := mom.2 x
  have center : expectation p (fun ω => Y ω - μ) = 0 := by
    rw [expectation_sub, expectation_const_of_sum hp.sum_eq_one, first, sub_self]
  change expectation p (fun ω => ((∑ i : ↥(A ω), c / m * x i) - μ) ^ 2) = _
  simp only [eq, expand, expectation_add, expectation_sub p (fun ω => c ^ 2 * (Y ω - μ) ^ 2),
    expectation_const_mul, expectation_const_of_sum hp.sum_eq_one, center]
  rw [second]
  unfold μ
  ring

/-- Coefficient of the sampling variance. -/
theorem alpha_nonneg (hN : 1 < N) (hm : m ≤ N) :
    0 ≤ (N - m : ℝ) / (m * (N - 1 : ℝ)) := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ N := by exact_mod_cast hm
  exact div_nonneg (sub_nonneg.mpr hm')
    (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hN'.le))

/-- The exact rule has constant risk on signs and smaller risk throughout the cube. -/
theorem equalizer (hp : IsProbVec p) (mom : RepeatSamplingMoments p A m)
    {v : ℝ} (hv : 0 ≤ v) (hv2 : v ^ 2 = (N - m : ℝ) / (m * (N - 1 : ℝ))) (x : Fin N → ℝ) :
    samplingError p A (fun _ => uniformVec (Fin N))
      (weighting fun _ _ => (1 / (1 + v)) / m) x =
        (v / (1 + v)) ^ 2 * expectation (uniformVec _) (fun i => x i ^ 2) := by
  rw [shrunk_risk hp mom, ← hv2]
  field_simp
  ring

end RepeatLower

end WeightedMeans.Statistics.Estimation
