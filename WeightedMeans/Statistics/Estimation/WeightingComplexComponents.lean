module

public import WeightedMeans.Statistics.Estimation.WeightingPolygon
public import WeightedMeans.Statistics.Estimation.WeightingPhaseStatement
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

@[expose] public section

/-! # Complex means and their two real coordinates -/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open MeasureTheory Finset

namespace ComplexDesign

variable {ι Ω : Type*}

theorem abs_complexPart_le (z : ℂ) (d : Bool) : ‖complexPart z d‖ ≤ ‖z‖ := by
  cases d
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

theorem measurable_complexPart (d : Bool) : Measurable (fun z => complexPart z d) := by
  cases d
  · exact Complex.continuous_re.measurable
  · exact Complex.continuous_im.measurable

theorem integral_complexPart [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℂ}
    (hX : Integrable X P) (d : Bool) :
    ∫ z, complexPart (X z) d ∂P = complexPart (∫ z, X z ∂P) d := by
  cases d
  · exact Complex.reCLM.integral_comp_comm hX
  · exact Complex.imCLM.integral_comp_comm hX

/-- The complex mean in each population coordinate. -/
def means (P : ι → Measure ℂ) (i : ι) : ℂ := ∫ z, z ∂P i

theorem norm_sub_sq_eq (x y : ℂ) :
    ‖x - y‖ ^ 2 = ∑ d, (complexPart x d - complexPart y d) ^ 2 := by
  simp [complexPart, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem norm_sq_parts (x : ℂ) :
    ‖x‖ ^ 2 = ∑ d, complexPart x d ^ 2 := by
  simpa [complexPart] using norm_sub_sq_eq x 0

theorem complexPart_sum [Fintype ι] (x : ι → ℂ) (d : Bool) :
    complexPart (∑ i, x i) d = ∑ i, complexPart (x i) d := by
  cases d <;> simp [complexPart, Complex.re_sum, Complex.im_sum]

end ComplexDesign

end WeightedMeans.Statistics.Estimation
