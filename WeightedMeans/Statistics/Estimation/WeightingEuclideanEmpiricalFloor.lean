module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanReplication

@[expose] public section

/-! # From a finite empirical experiment to independent outcomes

For every number of copies the exact comparison applies at a specified
enlarged covariance. Passing to the limit uses only a finite sum of real
residuals. Neither a limit of empirical measures nor a continuity assumption
on an estimator enters the proof.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

namespace Replication

variable {Ω : Type u} {ι : Type v} {S : Ω → Type w} {k n : ℕ}

open Filter Topology

variable [Fintype Ω] [Fintype ι] [DecidableEq ι]
  [∀ ω, Fintype (S ω)] [∀ ω, DecidableEq (S ω)] [DecidableEq (Σ ω, S ω)]
  {D : Set (ι → ℝ)} {m : Matrix ι ι ℝ × (ι → ℝ)}

/-- Fraction retained with `s` slots and `n` copies. A negative bound for
small numbers of copies is harmless. -/
def retention (s n : ℕ) : ℝ := (1 - (s : ℝ) ^ 2 / n) * max (1 - (s : ℝ) / n) 0

theorem tendsto_retention (s : ℕ) :
    Tendsto (fun t : ℕ => retention s (t + 1)) atTop (𝓝 1) := by
  have h (c : ℝ) : Tendsto (fun t : ℕ => 1 - c / ((t : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [mul_one_div, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)
  simpa only [retention, Nat.cast_add, Nat.cast_one, max_eq_left zero_le_one, one_mul] using
    (h ((s : ℝ) ^ 2)).mul ((h s).max (tendsto_const_nhds (x := (0 : ℝ))))

/-- Pointwise in the original draw, average over independent tags. -/
theorem retained [NeZero n] (hm : m ∈ momentsIn D) (J : (ω : Ω) → S ω → ι)
    (ω : Ω) (b : ι → ℝ) :
    retention (Fintype.card (S ω)) n * residual m J ω b ≤
      expectation (uniformVec (S ω → Fin n)) fun a =>
        linearResidual (copyCov n m) (observed (J ω) a) (target b) := by
  have hM := copyCov_psd n hm
  have hres := residual_nonnegative hm J ω b
  let f (a : S ω → Fin n) := linearResidual (copyCov n m) (observed (J ω) a) (target b)
  let r := max (1 - (Fintype.card (S ω) : ℝ) / n) 0
  have hf (a : S ω → Fin n) : 0 ≤ f a := nonnegative hM _ _
  have distinct (a : S ω → Fin n) (ha : Function.Injective a) :
      r * residual m J ω b ≤ f a := by
    obtain ⟨W, hW⟩ := exists_normal_equations hM (observed (J ω) a) (target b)
    let w (l : S ω) := W (J ω l, a l)
    have low := residual_le hm J ω b w
    refine (mul_le_mul_of_nonneg_left low (show 0 ≤ r from le_max_right _ _)).trans ?_
    unfold r
    rw [max_mul_of_nonneg _ _ (hres.trans low), zero_mul]
    refine max_le ?_ (hf a)
    unfold f
    rw [linearResidual_eq hM hW]
    exact copy_form hm (J ω) ha b W
  simpa only [retention, r, mul_assoc, Fintype.card_fin] using
    expectation_uniformVec_ge_of_injective f hf (mul_nonneg (le_max_right _ _) hres) distinct

/-- Finite empirical laws suffice to certify a dimension-dependent bound at
any prescribed first and second moments. -/
theorem finite_bound (hm : m ∈ momentsIn D) (n : ℕ) [NeZero n] {p : Ω → ℝ}
    (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (hk : 0 < k) (Q : Method k S) (R : ℝ)
    (hR : ∀ P ∈ finiteSphereLaws k D, outcomeError k p J b Q P ≤ R) :
    efficiency k * expectation p (fun ω =>
      retention (Fintype.card (S ω)) n * residual m J ω (b ω)) ≤ R := by
  have low := fixedCovarianceBound (mass S n p) (fun a => observed (J a.1) a.2)
    (fun a => target (b a.1)) (isProbVec_mass hp) (copyCov n m) (copyCov_psd n hm)
    k hk (liftMethod J Q) R
  have bound (x : ι × Fin n → Score k) (hx : ∀ z, ‖x z‖ ^ 2 = copyCov n m z z) :
      error k (mass S n p) (fun a => observed (J a.1) a.2) (fun a => target (b a.1))
        (liftMethod J Q) x ≤ R := by
    rw [error_eq]
    exact hR _ (empirical_mem hm.2.1 x fun z => (hx z).trans (copyCov_diag m z))
  refine le_trans ?_ (low bound)
  apply mul_le_mul_of_nonneg_left _ (efficiency_pos hk).le
  rw [expectation, expectation, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h := mul_le_mul_of_nonneg_left (retained (n := n) hm J ω (b ω)) (hp.nonneg ω)
  simpa only [expectation, mass, Finset.mul_sum, mul_assoc] using h

/-- **Exact coefficient for independent outcomes.** The numerical lower
bounds converge at each fixed finite design. -/
theorem outcome_floor (hm : m ∈ momentsIn D) {p : Ω → ℝ}
    (hp : IsProbVec p) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (hk : 0 < k) (Q : Method k S) (R : ℝ)
    (hR : ∀ P ∈ finiteSphereLaws k D, outcomeError k p J b Q P ≤ R) :
    efficiency k * expectation p (fun ω => residual m J ω (b ω)) ≤ R := by
  have h (ω : Ω) : Tendsto (fun t : ℕ => p ω *
      (retention (Fintype.card (S ω)) (t + 1) * residual m J ω (b ω)))
      atTop (𝓝 (p ω * residual m J ω (b ω))) := by
    simpa only [one_mul] using ((tendsto_retention (Fintype.card (S ω))).mul_const
      (residual m J ω (b ω))).const_mul (p ω)
  exact le_of_tendsto ((tendsto_finsetSum Finset.univ fun ω _ => h ω).const_mul (efficiency k))
    (Eventually.of_forall fun t => finite_bound hm (t + 1) hp J b hk Q R hR)

end Replication

end WeightedMeans.Statistics.Estimation.EuclideanMean
