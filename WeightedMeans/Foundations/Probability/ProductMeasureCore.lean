module

public import WeightedMeans.Foundations.Probability.Bridges
public import WeightedMeans.Foundations.Probability.Product

@[expose] public section

/-! # Product vectors and product measures (general finite coordinates) -/

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory

noncomputable section

section Pi

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, MeasurableSpace (V i)]

/-- The atoms of a finite product measure are the products of the coordinate
atoms. -/
theorem measureReal_pi_singleton (μ : ∀ i, Measure (V i)) [∀ i, SigmaFinite (μ i)]
    (x : ∀ i, V i) :
    (Measure.pi μ).real {x} = tensor (fun i a => (μ i).real {a}) x := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, tensor]

/-- The measure of a product of probability vectors is the product of their
measures. -/
theorem toMeasure_tensor [DecidableEq I] [∀ i, Fintype (V i)]
    [∀ i, MeasurableSingletonClass (V i)] {p : (i : I) → V i → ℝ}
    (hp : ∀ i, IsProbVec (p i)) :
    toMeasure (tensor p) (isProbVec_tensor hp) = Measure.pi fun i => toMeasure (p i) (hp i) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [toMeasure_apply_singleton, Measure.pi_singleton, tensor,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).nonneg (x i)]
  exact Finset.prod_congr rfl fun i _ => (toMeasure_apply_singleton (hp i) (x i)).symm

end Pi


end

end WeightedMeans.Foundations.Probability
