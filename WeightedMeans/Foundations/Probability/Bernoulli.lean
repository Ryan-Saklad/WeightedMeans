module

public import WeightedMeans.Foundations.Probability.Coupling

@[expose] public section

/-! # The Bernoulli law on `Bool`

`bernoulliVec p : Bool → ℝ` puts mass `p` on `true` and `1 - p` on `false`.
For `0 ≤ p ≤ 1` it is a probability vector, and two Bernoulli laws are at total
variation `|p - q|`. -/

namespace WeightedMeans.Foundations.Probability

noncomputable section

/-- The Bernoulli law with success probability `p`, as a vector on `Bool`. -/
def bernoulliVec (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

theorem bernoulliVec_apply_true (p : ℝ) : bernoulliVec p true = p := rfl

theorem bernoulliVec_apply_false (p : ℝ) : bernoulliVec p false = 1 - p := rfl

theorem isProbVec_bernoulliVec {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbVec (bernoulliVec p) :=
  ⟨fun b => by cases b <;> simp [bernoulliVec, h0, h1], by simp [bernoulliVec]⟩

/-- Two Bernoulli laws are at total variation `|p - q|`. -/
theorem totalVariation_bernoulliVec (p q : ℝ) :
    totalVariation (bernoulliVec p) (bernoulliVec q) = |p - q| := by
  rw [totalVariation, Fintype.sum_bool]
  change (|p - q| + |(1 - p) - (1 - q)|) / 2 = |p - q|
  rw [show (1 - p) - (1 - q) = -(p - q) by ring, abs_neg]
  ring

/-- Reading `false` as `true` turns the law with parameter `p` into the law
with parameter `1 - p`. -/
theorem bernoulliVec_comp_not (p : ℝ) : bernoulliVec p ∘ not = bernoulliVec (1 - p) := by
  funext b
  cases b <;> simp [bernoulliVec]

end

end WeightedMeans.Foundations.Probability
