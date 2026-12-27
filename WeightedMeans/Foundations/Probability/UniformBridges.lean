module

public import WeightedMeans.Foundations.Probability.Uniform
public import WeightedMeans.Foundations.Probability.Bridges
public import WeightedMeans.Foundations.Probability.UniformPMF

/-! # PMF and measure bridges for uniform vectors and fair coins -/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open MeasureTheory

variable {α : Type*} [Fintype α]

/-- The uniform vector read as a `PMF` is the uniform law. -/
theorem toPMF_uniformVec [Nonempty α] :
    toPMF (uniformVec α) isProbVec_uniformVec = uniformPMF α := by
  ext a
  rw [toPMF_apply, uniformPMF_apply, uniformVec_apply, one_div,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

/-- The atom masses of the uniform law are the uniform vector. -/
theorem ofPMF_uniformPMF [Nonempty α] : ofPMF (uniformPMF α) = uniformVec α := by
  rw [← toPMF_uniformVec, ofPMF_toPMF]

/-- The uniform vector read as a measure is the measure of the uniform law. -/
theorem toMeasure_uniformVec [Nonempty α] [MeasurableSpace α] :
    toMeasure (uniformVec α) isProbVec_uniformVec = (uniformPMF α).toMeasure := by
  rw [← toPMF_uniformVec]
  rfl

theorem toPMF_fairCoin : toPMF fairCoin isProbVec_fairCoin = uniformPMF Bool := by
  rw [← toPMF_uniformVec]
  congr 1

theorem ofPMF_uniformPMF_bool : ofPMF (uniformPMF Bool) = fairCoin := by
  rw [ofPMF_uniformPMF, fairCoin_eq_uniformVec]

theorem toMeasure_fairCoin [MeasurableSpace Bool] :
    toMeasure fairCoin isProbVec_fairCoin = (uniformPMF Bool).toMeasure := by
  rw [← toPMF_fairCoin]
  rfl

end WeightedMeans.Foundations.Probability
