module

public import WeightedMeans.Statistics.Estimation.WeightingMeanSampling
public import WeightedMeans.Statistics.Estimation.WeightingMeanSizes

@[expose] public section

/-! # Simultaneous real and complex sharpness for the plain mean

Choose the same uniform draw on the half-cube design and the same threshold
in the two experiments. In both cases a real sign population witnesses the
lower bound against any fixed weighting. The populations witnessing a failure
may depend on the weighting.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Real Filter ComplexFourier ComplexMeans WeightedMeans.Foundations.Probability

private theorem real_half_budget {r m : ℕ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t)
    {x : (Fin r → Bool) → ℝ} (hx : ∀ u, |x u| ≤ 1) :
    samplingError (uniformVec (Fin r × (Fin m → Fin r → Bool))) seenHalf
        (fun _ => uniformVec (Fin r → Bool)) (halfMethod t) x ≤
      (2 / π + 4 * t + 16 * r * exp (-(m : ℝ) * t ^ 2 / 4)) / r := by
  refine (samplingError_halfMethod_le ht hx).trans ?_
  rw [le_div_iff₀' (by positivity : (0 : ℝ) < r), mul_add,
    mul_div_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
  refine add_le_add le_rfl ?_
  have h : -2 * (m : ℝ) * t ^ 2 ≤ -(m : ℝ) * t ^ 2 / 4 := by
    linarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg t)]
  rw [← mul_assoc]
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) r]) (exp_le_exp.2 h)
    (by positivity) (by positivity)

/-- No fixed improvement over either factor is possible even when the same
uniform sampling design serves both experiments and the target never changes. -/
theorem simultaneousMeanSharp : SimultaneousMeanSharp := by
  intro c d hc hd
  have hc' := max_lt hc (by positivity : (0 : ℝ) < π / 2)
  have hd' := max_lt hd (by positivity : (0 : ℝ) < 4 / π)
  obtain ⟨n, ⟨gr, gc⟩, hn⟩ := ((eventual_gaps hc' hd').and (eventually_ge_atTop 2)).exists
  have hn' : 0 < n := by omega
  let r := n ^ 8
  let m := n ^ 4
  let t := 1 / (n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hR : 0 ≤ budget (2 / π) 4 n := by unfold budget; positivity
  have hC : 0 ≤ budget (π / 4) (2 * π) n := by unfold budget; positivity
  have hL := (mul_nonneg (le_max_right c 0) hR).trans_lt gr
  exact ⟨Fin r × (Fin m → Fin r → Bool), Fin r → Bool, inferInstance, inferInstance,
    seenHalf, halfMethod t, pairedMethod t, frontier n, _, _, isProbVec_uniformVec,
    isProbVec_uniformVec, hL, hR, hC, gr, gc,
    fun _ hx => real_half_budget hr ht hx, fun _ hx => complexMeanError_pairedMethod_le hr ht hx,
    exists_samplingError_weighting_ge hr (fits hn), exists_complexMeanError_weighting_ge hr (fits hn)⟩

end WeightedMeans.Statistics.Estimation
