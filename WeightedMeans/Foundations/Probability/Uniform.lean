module

public import WeightedMeans.Foundations.Probability.Vector

/-! # The uniform vector and the fair coin

`uniformVec α` puts mass `1 / |α|` on every point of a finite type. On a
nonempty type it is a probability vector (`isProbVec_uniformVec`).
`fairCoin : Bool → ℝ` is the constant `1/2`, the instance `uniformVec Bool`
(`fairCoin_eq_uniformVec`). -/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

variable (α : Type*) [Fintype α]

/-- The uniform vector on a finite type: mass `1 / |α|` at every point. -/
noncomputable def uniformVec : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)

variable {α}

@[simp] theorem uniformVec_apply (a : α) : uniformVec α a = 1 / (Fintype.card α : ℝ) := rfl

theorem isProbVec_uniformVec [Nonempty α] : IsProbVec (uniformVec α) := isProbVec_uniform

theorem uniformVec_pos [Nonempty α] (a : α) : 0 < uniformVec α a := by
  simp [Fintype.card_pos]

/-- The fair coin as a real vector on `Bool`. -/
noncomputable def fairCoin (_ : Bool) : ℝ := 1 / 2

@[simp] theorem fairCoin_apply (b : Bool) : fairCoin b = 1 / 2 := rfl

/-- The fair coin is the uniform vector on `Bool`. -/
theorem fairCoin_eq_uniformVec : fairCoin = uniformVec Bool := by
  funext b; simp

theorem isProbVec_fairCoin : IsProbVec fairCoin :=
  fairCoin_eq_uniformVec ▸ isProbVec_uniformVec

end WeightedMeans.Foundations.Probability
