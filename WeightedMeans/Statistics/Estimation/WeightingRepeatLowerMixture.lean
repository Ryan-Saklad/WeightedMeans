module

public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerBayes
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerVariance
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerStatement
public import WeightedMeans.Foundations.Probability.Channel
import Mathlib.Tactic

@[expose] public section

/-! # Mixing fixed-size samples

First draw a label, then take a uniform sample of the given size. All inclusion
probabilities are conditional on the first draw. The lower bound uses one signed
law for this entire experiment.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {τ Ω : Type*} [Fintype τ] [Fintype Ω]

theorem iterated (d : τ → ℝ) (R : τ → Ω → ℝ) (f : τ × Ω → ℝ) :
    expectation (Function.uncurry (jointMass d R)) f = expectation d fun t => expectation (R t) fun ω => f (t, ω) := by
  simp only [expectation, Function.uncurry, jointMass, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem draw_prob {d : τ → ℝ} {R : τ → Ω → ℝ} (hd : IsProbVec d)
    (hR : ∀ t, IsProbVec (R t)) : IsProbVec (Function.uncurry (jointMass d R)) := by
  exact isProbVec_jointMass hd hR

theorem strict_mixture {d : τ → ℝ} (hd : IsProbVec d) {f g : τ → ℝ}
    (hlt : ∀ t, f t < g t) : expectation d f < expectation d g := by
  obtain ⟨i, hi⟩ := hd.exists_pos
  exact sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hlt t).le (hd.nonneg t))
    ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hlt i) hi⟩

theorem counterexample_of_floor {N : ℕ} (hN : 0 < N) {p : Ω → ℝ} (hp : IsProbVec p)
    (A : Ω → Finset (Fin N)) (K : Ω → ℕ) (C : ℝ) {s E : ℝ} (hs : 0 < s)
    (w : (ω : Ω) → ↥(A ω) → ℝ)
    (exactRisk : ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
      samplingError p A (fun _ => uniformVec (Fin N)) (weighting w) x ≤ E)
    (gap : C * E < expectation p
      (fun ω => s / ((1 + s) * ((A ω).card * (K ω : ℝ) + s)))) :
    RepeatCounterexample p A K C := by
  have : NeZero N := ⟨hN.ne'⟩
  refine ⟨E, _, gap, ⟨w, exactRisk⟩, fun Q => ?_⟩
  have h := weightingRepeatLowerBayes p (fun _ l => (l.1 : Fin N)) (fun _ => uniformVec (Fin N))
    hp (fun _ => isProbVec_uniformVec.sum_eq_one) s hs Q
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] using h

/-- Mix fixed-size simple random samples and record the inclusion law and risk bound. -/
theorem sample_plan {N : ℕ} (hN : 1 < N) {d : τ → ℝ} (hd : IsProbVec d)
    {m : τ → ℕ} (hm0 : ∀ t, 0 < m t) (hm : ∀ t, m t ≤ N) :
    ∃ (p : τ × Equiv.Perm (Fin N) → ℝ) (A : τ × Equiv.Perm (Fin N) → Finset (Fin N)),
      IsProbVec p ∧ (∀ ω, (A ω).card = m ω.1) ∧
      (∀ (i : Fin N) (f : τ → ℝ),
        expectation p (fun ω => if i ∈ A ω then f ω.1 else 0) =
          expectation d (fun t => (m t : ℝ) / N * f t)) ∧
      ∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
        samplingError p A (fun _ => uniformVec (Fin N))
          (weighting fun ω _ => 1 / (m ω.1 : ℝ)) x ≤
            expectation p (fun ω => (N - m ω.1 : ℝ) / (m ω.1 * (N - 1 : ℝ))) := by
  let Ω := Equiv.Perm (Fin N)
  let R (_ : τ) := uniformVec Ω
  let A (ω : τ × Ω) := sample (hm ω.1) ω.2
  have hR (t : τ) : IsProbVec (R t) := isProbVec_uniformVec
  have hp := draw_prob hd hR
  refine ⟨Function.uncurry (jointMass d R), A, hp, fun ω => sample_card (hm ω.1) ω.2, ?_, ?_⟩
  · intro i f
    rw [iterated]
    refine congrArg (expectation d) (funext fun t => ?_)
    have h := expectation_mul_const (uniformVec _) (seen (hm t) i) (f t)
    rw [seen_mean] at h
    simpa only [R, A, seen, ite_mul, one_mul, zero_mul] using h
  · intro x hx
    unfold samplingError
    rw [iterated, iterated]
    refine expectation_mono hd.nonneg fun t => ?_
    exact (sample_error_le hN (hm t) (hm0 t) hx).trans_eq
      (expectation_const_of_sum (hR t).sum_eq_one _).symm

/-- The outer draw can include both the repetition count and the random rounding coin. -/
theorem mixture_counterexample {N : ℕ} (hN : 1 < N) {d : τ → ℝ} (hd : IsProbVec d)
    {m k : τ → ℕ} (hm0 : ∀ t, 0 < m t) (hm : ∀ t, m t ≤ N) {C s : ℝ} (hs : 0 < s)
    (gap : ∀ t, C * ((N - m t : ℝ) / (m t * (N - 1 : ℝ))) <
      s / ((1 + s) * ((m t : ℝ) * k t + s))) :
    ∃ (p : τ × Equiv.Perm (Fin N) → ℝ) (A : τ × Equiv.Perm (Fin N) → Finset (Fin N)),
      IsProbVec p ∧ (∀ (i : Fin N) (f : τ → ℝ),
        expectation p (fun ω => if i ∈ A ω then f ω.1 else 0) =
          expectation d (fun t => (m t : ℝ) / N * f t)) ∧
      RepeatCounterexample p A (fun ω => k ω.1) C := by
  obtain ⟨p, A, hp, size, freq, upper⟩ := sample_plan hN hd hm0 hm
  refine ⟨p, A, hp, freq, counterexample_of_floor (by omega) hp A _ C hs
    (fun ω _ => 1 / (m ω.1 : ℝ)) upper ?_⟩
  rw [← expectation_const_mul]
  refine strict_mixture hp fun ω => ?_
  rw [size]
  exact gap ω.1

end RepeatLower

end WeightedMeans.Statistics.Estimation
