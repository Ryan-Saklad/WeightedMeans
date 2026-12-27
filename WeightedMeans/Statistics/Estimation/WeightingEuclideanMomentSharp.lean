module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanMomentStatement
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanBlocks
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSharp
import WeightedMeans.Statistics.Estimation.WeightingEuclideanChi
import Mathlib.Tactic

/-! # Sharpness with second moments alone

The scalar block transfer in WeightingMomentSharp supplies the construction.
Coalescing all linear maps attached to one original unit handles general
affine competitors. Diagonal selection of the block sizes preserves one
common sequence for all fixed output dimensions and comparison factors.
-/

@[expose] public section

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Finset Filter MeasureTheory
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal Topology

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] {k : ℕ} {A : Ω → Finset ι}
  {c d : ℝ}

/-- A smaller proposed factor is ruled out by the same design. -/
theorem MomentGap.mono (h : MomentGap k A d) (hcd : c ≤ d) : MomentGap k A c := by
  obtain ⟨hp, hi, E, e, hE, he, all⟩ := h
  refine ⟨hp, hi, E, e, hE, he, fun m hm => ?_⟩
  obtain ⟨Q, lip, small, large⟩ := all m hm
  refine ⟨Q, lip, small, fun z W => ?_⟩
  obtain ⟨a, ha, gap⟩ := large z W
  exact ⟨a, ha, (mul_le_mul_of_nonneg_right (max_le_max hcd le_rfl) hE.le).trans_lt gap⟩

private theorem affine_obstruction {B : ℝ} {e : Score k}
    (large : ∀ (z : Ω → Score k) (W : (ω : Ω) → A ω → Score k →ₗ[ℝ] Score k),
      ∃ a : ι → ℝ, (∀ i, |a i| = 1) ∧
        B < error k (uniformVec Ω) A (fun _ => uniformVec ι)
          (affineEstimate k z W) (fun i => a i • e))
    {N m : ℕ} (hN : 0 < N)
    (z : Ω → Score k) (W : (ω : Ω) → ↥(blockDraw N (A ω)) × Fin m → Score k →ₗ[ℝ] Score k) :
    ∃ a : ι × Fin N → ℝ, (∀ i, |a i| = 1) ∧
      B < outcomeError k (uniformVec Ω) (fun _ j => (j.1 : ι × Fin N))
        (fun _ => uniformVec (ι × Fin N)) (affineEstimate k z W)
        (fun i => Measure.dirac (a i • e)) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let S (ω) := ↥(blockDraw N (A ω)) × Fin m
  let pos (ω) (j : S ω) : A ω := ⟨j.1.val.1, (mem_product.mp j.1.property).1⟩
  let V (ω) (i : A ω) := ∑ j, if pos ω j = i then W ω j else 0
  obtain ⟨a, ha, strict⟩ := large z V
  let dup (j : ι × Fin N) := a j.1
  have collapse (ω) : affineEstimate k z V ω (fun i => a i • e) =
      affineEstimate k z W ω (fun j => dup j.1 • e) := by
    simp only [affineEstimate, V, LinearMap.sum_apply]
    rw [sum_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single_of_mem (pos ω j) (mem_univ _) ?_, ite_eq_left rfl]
    intro i _ hi
    rw [ite_eq_right (Ne.symm hi), LinearMap.zero_apply]
  have target : (∑ j, uniformVec (ι × Fin N) j • (dup j • e)) =
      ∑ i, uniformVec ι i • (a i • e) := by
    have hu : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
    rw [Fintype.sum_prod_type]
    simp only [uniformVec_prod_apply, dup, ← sum_smul, ← mul_sum, hu.sum_eq_one, mul_one]
  refine ⟨dup, fun j => ha _, ?_⟩
  rw [outcomeError_dirac, target]
  unfold error at strict
  simp_rw [collapse] at strict
  exact strict

/-- Replicate a fixed hard design into sufficiently large blocks.
Strict slack between c and d absorbs both errors in the risk bound. -/
theorem eventually_momentGap
    (hcd : max c 0 < d) (hp : IsProbVec (uniformVec Ω)) (hi : IsProbVec (uniformVec ι))
    {Q : Method k fun ω => ↥(A ω)} {B : ℝ} {e : Score k}
    (hB : 0 < B) (he : ‖e‖ = 1) (lip : ∀ ω, LipschitzWith 3 (Q ω))
    (small : ∀ x : ι → Score k, (∀ i, ‖x i‖ ≤ 1) →
      error k (uniformVec Ω) A (fun _ => uniformVec ι) Q x ≤ B)
    (large : ∀ (z : Ω → Score k) (W : (ω : Ω) → A ω → Score k →ₗ[ℝ] Score k),
      ∃ a : ι → ℝ, (∀ i, |a i| = 1) ∧
        max d 0 * B < error k (uniformVec Ω) A (fun _ => uniformVec ι)
          (affineEstimate k z W) (fun i => a i • e)) :
    ∀ᶠ N : ℕ in atTop, MomentGap k (fun ω => blockDraw N (A ω)) c := by
  obtain ⟨c', hcc, hc'd⟩ := exists_between hcd
  have hc : 0 < c' := (le_max_right _ _).trans_lt hcc
  let a := (d - c') / (2 * c')
  have ha : 0 < a := div_pos (sub_pos.mpr hc'd) (by positivity)
  have close : c' * (1 + a) < d := by
    unfold a
    field_simp
    linarith only [hc'd]
  let p := uniformVec Ω
  let b (_ : Ω) := uniformVec ι
  let C := (1 + a⁻¹) * ((3 : ℝ≥0) : ℝ) ^ 2 *
    (expectation p fun ω => ((A ω).card : ℝ))
  let E (N : ℕ) := (1 + a) * B + C / N
  have conv : Tendsto (fun N : ℕ => c' * E N) atTop (𝓝 (c' * ((1 + a) * B))) := by
    have h := ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_add ((1+a) * B)
    simpa only [E, add_zero] using h.const_mul c'
  have margin : c' * ((1 + a) * B) < max d 0 * B := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (close.trans_le (le_max_left _ _)) hB
  filter_upwards [conv.eventually (gt_mem_nhds margin), eventually_gt_atTop 0] with N strict hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hE : 0 < E N := by
    have hcard : 0 ≤ expectation p (fun ω => ((A ω).card : ℝ)) :=
      expectation_nonneg hp.nonneg fun _ => by positivity
    unfold E C
    positivity
  have target : blockTarget N b = (fun _ => uniformVec (ι × Fin N)) :=
    funext fun _ => funext fun z => (uniformVec_prod_apply z).symm
  have hu : IsProbVec (uniformVec (Fin N)) := isProbVec_uniformVec
  have hi' : IsProbVec (uniformVec (ι × Fin N)) := by
    refine ⟨fun z => (uniformVec_prod_apply z).symm ▸ mul_nonneg (hi.nonneg _) (hu.nonneg _), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [uniformVec_prod_apply, ← mul_sum, hu.sum_eq_one, mul_one, hi.sum_eq_one]
  refine ⟨hp, hi', E N, e, hE, he, fun m hm => ?_⟩
  let slot : Fin m := ⟨0, hm⟩
  refine ⟨blockEstimate k A N slot Q, fun ω => lipschitzWith_blockEstimate (lip ω) hN slot, ?_, ?_⟩
  · intro P hP
    obtain ⟨ball, ig, risk⟩ := blockAverageRiskBound k p A b Q 3 hp lip N m slot hN a ha P hP
    rw [target] at ig risk
    exact ⟨ig, risk.trans (add_le_add
      (mul_le_mul_of_nonneg_left (small _ ball) (by positivity)) le_rfl)⟩
  · intro z W
    obtain ⟨y, hy, far⟩ := affine_obstruction large hN z W
    exact ⟨y, hy, ((mul_lt_mul_of_pos_right hcc hE).trans strict).trans far⟩

private theorem choose_lengths (P : ℕ → ℕ → ℕ → ℕ → Prop) :
    ∃ N : ℕ → ℕ, ∀ n, 0 < N n ∧
      ∀ k j, k ≤ n → j ≤ n → (∀ᶠ M : ℕ in atTop, P n k j M) → P n k j (N n) := by
  have pick (n : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ t : Fin (n+1) × Fin (n+1),
      (∀ᶠ M : ℕ in atTop, P n t.1 t.2 M) → P n t.1 t.2 N := by
    apply Eventually.exists (f := atTop)
    refine (eventually_gt_atTop 0).and (eventually_all.mpr fun t => ?_)
    by_cases h : ∀ᶠ M : ℕ in atTop, P n t.1 t.2 M
    · exact h.mono fun _ ok _ => ok
    · exact Eventually.of_forall fun _ hw => (h hw).elim
  choose N pos good using pick
  exact ⟨N, fun n => ⟨pos n, fun k j hk hj =>
    good n (⟨k, Nat.lt_succ_of_le hk⟩, ⟨j, Nat.lt_succ_of_le hj⟩)⟩⟩

/-- The length chosen at n works for all k and reciprocal slacks with
integer indices at most n whenever they hold for all sufficiently large
lengths. Thus no dependence on the eventual dimension is needed. -/
theorem sharpMoments_of_sharp (hard : Sharp) : SharpMoments := by
  obtain ⟨Ω, ι, _, _, A, exactGap⟩ := hard
  let f (k j : ℕ) := 1 / efficiency k - 1 / ((j:ℝ) + 1)
  let P (n k j N : ℕ) := MomentGap k (fun ω => blockDraw N (A n ω)) (f k j)
  obtain ⟨N, hN⟩ := choose_lengths P
  refine ⟨Ω, fun n => ι n × Fin (N n), inferInstance, fun _ => inferInstance,
    fun n ω => blockDraw (N n) (A n ω), ?_⟩
  intro k hk c hc
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have hcf : c ≤ f k j := by unfold f; linarith
  have hf : f k j < 1 / efficiency k :=
    sub_lt_self _ (by positivity)
  obtain ⟨d, hfd, hd⟩ := exists_between (max_lt hf (one_div_pos.mpr (efficiency_pos hk)))
  filter_upwards [exactGap k hk d hd, eventually_ge_atTop k, eventually_ge_atTop j]
    with n h hn hj'
  obtain ⟨hp, hi, Q, B, e, hB, he, lip, small, large⟩ := h
  have eventual : ∀ᶠ M : ℕ in atTop, P n k j M :=
    eventually_momentGap hfd hp hi hB he lip small large
  exact MomentGap.mono ((hN n).2 k j hn hj' eventual) hcf

/-- The verified exact designs give one hard sequence for independent
Euclidean outcomes in every fixed dimension. -/
theorem sharpMoments : SharpMoments :=
  sharpMoments_of_sharp sharp

end WeightedMeans.Statistics.Estimation.EuclideanMean
