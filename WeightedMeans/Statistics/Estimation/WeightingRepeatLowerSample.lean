module

public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

@[expose] public section

/-! # Simple random sampling by a random permutation

The first and second inclusion probabilities here give the classical finite-population
correction. See Cochran, Sampling Techniques (1977), Thm. 2.2 and §2.6, and Meng (2026), Hexagon
2612.02284v1, for the related correction in unequal probability sampling.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Finset MeasureTheory
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision


namespace RepeatLower

variable {N m : ℕ}

/-- Read every site whose rank lies in the first `m` places. -/
def sample (hm : m ≤ N) (ω : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  (univ.map (Fin.castLEEmb hm)).map ω.symm.toEmbedding

@[simp] theorem sample_card (hm : m ≤ N) (ω : Equiv.Perm (Fin N)) :
    (sample hm ω).card = m := by simp [sample]

theorem sample_mem (hm : m ≤ N) (ω : Equiv.Perm (Fin N)) (i : Fin N) :
    i ∈ sample hm ω ↔ ω i ∈ univ.map (Fin.castLEEmb hm) := by
  rw [sample, mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa using hj
  · exact fun h => ⟨ω i, h, ω.symm_apply_apply _⟩

/-- Inclusion indicator for simple random sampling. -/
def seen (hm : m ≤ N) (i : Fin N) (ω : Equiv.Perm (Fin N)) : ℝ :=
  if i ∈ sample hm ω then 1 else 0

theorem seen_sum (hm : m ≤ N) (ω : Equiv.Perm (Fin N)) : ∑ i, seen hm i ω = m := by
  simp [seen]

theorem seen_mul_self (hm : m ≤ N) (i : Fin N) (ω : Equiv.Perm (Fin N)) :
    seen hm i ω * seen hm i ω = seen hm i ω := by
  unfold seen
  split <;> simp

theorem seen_shift (hm : m ≤ N) (i : Fin N) (ω τ : Equiv.Perm (Fin N)) :
    seen hm i (ω * τ) = seen hm (τ i) ω := by simp [seen, sample_mem]

theorem perm_right (f : Equiv.Perm (Fin N) → ℝ) (τ : Equiv.Perm (Fin N)) :
    expectation (uniformVec _) (fun ω => f (ω * τ)) = expectation (uniformVec _) f :=
  Equiv.sum_comp (Equiv.mulRight τ) (fun ω => uniformVec _ ω * f ω)

theorem seen_mean (hm : m ≤ N) (i : Fin N) :
    expectation (uniformVec _) (seen hm i) = (m : ℝ) / N := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have all (j : Fin N) : expectation (uniformVec _) (seen hm j) =
      expectation (uniformVec _) (seen hm i) := by
    simpa only [seen_shift, Equiv.swap_apply_left] using perm_right (seen hm i) (Equiv.swap i j)
  have h := expectation_sum univ (uniformVec _) (seen hm)
  simp only [seen_sum, expectation_const_of_sum isProbVec_uniformVec.sum_eq_one, all,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact (eq_div_iff hN.ne').mpr (by rw [mul_comm]; exact h.symm)

theorem seen_pair (hN : 1 < N) (hm : m ≤ N) {i j : Fin N} (hne : i ≠ j) :
    expectation (uniformVec _) (fun ω => seen hm i ω * seen hm j ω) =
      (m : ℝ) / N * (m - 1 : ℝ) / (N - 1 : ℝ) := by
  let f (l : Fin N) (ω : Equiv.Perm (Fin N)) := seen hm i ω * seen hm l ω
  let r := expectation (uniformVec _) (f j)
  have one (l : Fin N) : expectation (uniformVec _) (f l) =
      r + if l = i then (m : ℝ) / N - r else 0 := by
    by_cases h : l = i
    · simp only [h, ↓reduceIte, f, seen_mul_self, seen_mean]
      ring
    rw [ite_eq_right h, add_zero]
    simpa only [f, seen_shift, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hne (Ne.symm h)] using perm_right (f j) (Equiv.swap j l)
  have h := expectation_sum univ (uniformVec _) f
  have sumf (ω) : ∑ l, f l ω = seen hm i ω * m := by
    simp only [f, ← mul_sum, seen_sum]
  simp only [sumf, expectation_mul_const, seen_mean, one, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  change r = _
  apply (eq_div_iff (sub_pos.mpr hN').ne').mpr
  linarith only [h]

end RepeatLower

end WeightedMeans.Statistics.Estimation
