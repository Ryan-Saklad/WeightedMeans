module

public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

@[expose] public section

/-! # Attained diagonal prices for second-moment budgets

This is the separating-hyperplane proof of Slater duality specialized to a
covariance matrix and independent nonnegative variances. See Boyd and
Vandenberghe, *Convex Optimization*, §§5.2.3 and 5.3.2. A strictly positive
budget suffices even if the set of possible budgets has empty interior.

A supporting price applied to the optimizer plus a free covariance or free
independent variances bounds their respective payoffs. Applied to the zero
matrix with no variances it bounds the price of every budget.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix

variable {ι : Type*} [Fintype ι] {D : Set (ι → ℝ)} {n : ι → ℝ}
  {G : Matrix ι ι ℝ →ₗ[ℝ] ℝ}

/-- The first coordinate relaxes each moment budget. The second is a
strict lower bound on a possible payoff. Strict inequalities make the
perturbation set open without assumptions on the dimension of D. -/
private def momentPerturbations (D : Set (ι → ℝ)) (G : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (n : ι → ℝ) :
    Set ((ι → ℝ) × ℝ) :=
  {z | ∃ M : Matrix ι ι ℝ, M.PosSemidef ∧ ∃ d ∈ D, ∃ s : ι → ℝ, 0 ≤ s ∧
    (∀ i, M i i + s i - d i < z.1 i) ∧ z.2 < G M + n ⬝ᵥ s}

private theorem open_momentPerturbations : IsOpen (momentPerturbations D G n) := by
  rw [isOpen_iff_forall_mem_open]
  rintro z ⟨M, hM, d, hd, s, hs, hx, ht⟩
  let U := {w : (ι → ℝ) × ℝ | ∀ i, M i i + s i - d i < w.1 i}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  refine ⟨U ∩ {w | w.2 < G M + n ⬝ᵥ s}, ?_, hU.inter (isOpen_lt continuous_snd continuous_const),
    hx, ht⟩
  exact fun w hw => ⟨M, hM, d, hd, s, hs, hw.1, hw.2⟩

private theorem convex_momentPerturbations (cD : Convex ℝ D) :
    Convex ℝ (momentPerturbations D G n) := by
  rintro x ⟨M, hM, d, hd, s, hs, hx, ht⟩ y ⟨N, hN, e, he, r, hr, hy, hu⟩ a b ha hb hab
  have strict {x y v w : ℝ} (h : x < y) (k : v < w) : a*x + b*v < a*y + b*w := by
    rcases ha.eq_or_lt with h0 | hpos
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le ha)
        (mul_lt_mul_of_pos_left k (by linarith))
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hpos)
        (mul_le_mul_of_nonneg_left k.le hb)
  refine ⟨a • M + b • N, (hM.smul ha).add (hN.smul hb), a • d + b • e,
    cD hd he ha hb hab, a • s + b • r, fun i =>
      add_nonneg (mul_nonneg ha (hs i)) (mul_nonneg hb (hr i)), fun i => ?_, ?_⟩
  · change a * M i i + b * N i i + (a * s i + b * r i) - (a * d i + b * e i) <
      a * x.1 i + b * y.1 i
    linarith only [strict (hx i) (hy i)]
  · change a * x.2 + b * y.2 < G (a • M + b • N) + n ⬝ᵥ (a • s + b • r)
    simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith only [strict ht hu]

private theorem moment_price {V : ℝ} (hn : 0 ≤ n) (cD : Convex ℝ D)
    (strict : ∃ d ∈ D, ∀ i, 0 < d i)
    (bound : ∀ m ∈ momentsIn D, G m.1 + n ⬝ᵥ (m.2 - m.1.diag) ≤ V) :
    ∃ l : ι → ℝ, ∀ M : Matrix ι ι ℝ, M.PosSemidef → ∀ d ∈ D, ∀ s : ι → ℝ, 0 ≤ s →
      G M + n ⬝ᵥ s ≤ V + l ⬝ᵥ (M.diag + s - d) := by
  classical
  have outside : ((0, V) : (ι → ℝ) × ℝ) ∉ momentPerturbations D G n := by
    rintro ⟨M, hM, d, hd, s, hs, hx, ht⟩
    have le : s ≤ d - M.diag := fun i => by
      have := hx i
      change M i i + s i - d i < 0 at this
      change s i ≤ d i - M i i
      linarith
    have feasible : (M, d) ∈ momentsIn D :=
      ⟨hM, hd, fun i => sub_nonneg.mp ((hs i).trans (le i))⟩
    exact ht.not_ge ((add_le_add le_rfl (dotProduct_le_dotProduct_of_nonneg_left le hn)).trans
      (bound _ feasible))
  obtain ⟨f, sep⟩ := geometric_hahn_banach_open_point (convex_momentPerturbations cD)
    open_momentPerturbations outside
  obtain ⟨d₀, hd₀, pos⟩ := strict
  have hV : 0 ≤ V := by
    have hf : ((0, d₀) : Matrix ι ι ℝ × (ι → ℝ)) ∈ momentsIn D :=
      ⟨PosSemidef.zero, hd₀, fun i => (pos i).le⟩
    have b := bound _ hf
    simp only [map_zero, diag_zero, sub_zero, zero_add] at b
    exact (dotProduct_nonneg_of_nonneg hn (fun i => (pos i).le)).trans b
  let c := f (0, 1)
  have time (t : ℝ) : f (0, t) = t * c := by
    rw [show ((0, t) : (ι → ℝ) × ℝ) = t • ((0, 1) : (ι → ℝ) × ℝ) by simp, map_smul]
    rfl
  have hc : 0 < c := by
    have b := sep (0, -1) ⟨0, PosSemidef.zero, d₀, hd₀, 0, le_rfl,
      fun i => by simpa using pos i, by simp⟩
    rw [time, time] at b
    nlinarith
  let l (i : ι) := -f (Pi.single i 1, 0) / c
  have space (u : ι → ℝ) : f (u, 0) = -(l ⬝ᵥ u) * c := by
    let L := f.toLinearMap.comp (LinearMap.inl ℝ (ι → ℝ) ℝ)
    change L u = _
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : ι => ℝ) u]
    rw [map_sum, dotProduct, ← Finset.sum_neg_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change L (Pi.single i (u i)) = _
    rw [show Pi.single i (u i) = u i • (Pi.single i 1 : ι → ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    change u i * f (Pi.single i 1, 0) = _
    unfold l
    field_simp
  refine ⟨l, fun M hM d hd s hs => ?_⟩
  let u := M.diag + s - d
  let t := G M + n ⬝ᵥ s
  let g (e : ℝ) := f (u + e • (1 : ι → ℝ), t-e)
  have h : Set.Ioi (0 : ℝ) ⊆ {e | g e ≤ f (0, V)} := by
    intro e he
    refine (sep _ ⟨M, hM, d, hd, s, hs, ?_, ?_⟩).le
    · intro i; simpa [u] using he
    · exact sub_lt_self t he
  have z : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
  have cont : Continuous g := by unfold g; fun_prop
  have b := closure_minimal h (isClosed_le cont continuous_const) z
  change g 0 ≤ _ at b
  simp only [g, zero_smul, add_zero, sub_zero] at b
  rw [show (u, t) = (u, (0 : ℝ)) + (0, t) by simp, map_add, space, time, time] at b
  exact le_of_mul_le_mul_right (by change t*c ≤ (V + l ⬝ᵥ u)*c; linarith only [b]) hc

/-- A linear covariance payoff with nonnegative prices on independent
variances has an attained diagonal dual. The same budget is optimal for the
primal payoff and for the supporting price. -/
theorem moment_diagonal_dual (G : Matrix ι ι ℝ →ₗ[ℝ] ℝ) (hn : 0 ≤ n)
    (cD : Convex ℝ D) (kD : IsCompact D) (strict : ∃ d ∈ D, ∀ i, 0 < d i) :
    ∃ m ∈ momentsIn D, ∃ l : ι → ℝ, n ≤ l ∧
      (∀ M : Matrix ι ι ℝ, M.PosSemidef → G M ≤ l ⬝ᵥ M.diag) ∧
      (∀ d ∈ D, l ⬝ᵥ d ≤ l ⬝ᵥ m.2) ∧
      G m.1 + n ⬝ᵥ (m.2 - m.1.diag) = l ⬝ᵥ m.2 := by
  classical
  obtain ⟨d₀, hd₀, pos⟩ := strict
  have ne : (momentsIn D).Nonempty :=
    ⟨(0, d₀), PosSemidef.zero, hd₀, fun i => (pos i).le⟩
  let value (m : Matrix ι ι ℝ × (ι → ℝ)) := G m.1 + n ⬝ᵥ (m.2 - m.1.diag)
  have hv : Continuous value := (G.continuous_of_finiteDimensional.comp continuous_fst).add
    (continuous_const.dotProduct (continuous_snd.sub continuous_fst.matrix_diag))
  obtain ⟨m, hm, best⟩ := (isCompact_momentsIn kD).exists_isMaxOn ne hv.continuousOn
  obtain ⟨l, price⟩ := moment_price hn cD ⟨d₀, hd₀, pos⟩ (G := G) (V := value m)
    (fun _ h => best h)
  let s := m.2 - m.1.diag
  have hs : 0 ≤ s := fun i => sub_nonneg.mpr (hm.2.2 i)
  have marginal (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (r : ι → ℝ) (hr : 0 ≤ r) :
      G M + n ⬝ᵥ r ≤ l ⬝ᵥ (M.diag + r) := by
    have h := price _ (hm.1.add hM) _ hm.2.1 _ (add_nonneg hs hr)
    rw [diag_add, show m.1.diag + M.diag + (s+r) - m.2 = M.diag + r by unfold s; abel,
      map_add, dotProduct_add] at h
    change G m.1 + G M + (n ⬝ᵥ s + n ⬝ᵥ r) ≤ G m.1 + n ⬝ᵥ s + l ⬝ᵥ (M.diag + r) at h
    linarith only [h]
  have nl : n ≤ l := by
    intro i
    have posi : 0 ≤ (Pi.single i 1 : ι → ℝ) := by
      intro j; by_cases h : j = i <;> simp [h]
    simpa using marginal 0 PosSemidef.zero _ posi
  have major (M : Matrix ι ι ℝ) (hM : M.PosSemidef) : G M ≤ l ⬝ᵥ M.diag := by
    simpa using marginal M hM 0 le_rfl
  have cost (d) (hd : d ∈ D) : l ⬝ᵥ d ≤ value m := by
    have b := price 0 PosSemidef.zero d hd 0 le_rfl
    simp only [map_zero, dotProduct_zero, zero_add, diag_zero, zero_sub, dotProduct_neg] at b
    linarith only [b]
  have dual : value m ≤ l ⬝ᵥ m.2 := by
    have b := add_le_add (major _ hm.1) (dotProduct_le_dotProduct_of_nonneg_right nl hs)
    rwa [← dotProduct_add, show m.1.diag + s = m.2 by unfold s; abel] at b
  exact ⟨m, hm, l, nl, major, fun d hd => (cost d hd).trans dual, dual.antisymm (cost _ hm.2.1)⟩

end WeightedMeans.Statistics.Estimation
