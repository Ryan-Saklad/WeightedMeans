module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Uniform
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Linear estimation with complex-valued data

A draw specifies both a list of observed coordinates and a linear target.
Coordinates may repeat in that list. A method can be any function of the draw
and the observed values. Its risk on a fixed population is a finite sum.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open WeightedMeans.Foundations.Decision

universe u v w

/-- A method sees the draw and the complex values in its observation slots. -/
abbrev ComplexMethod {Ω : Type u} (S : Ω → Type w) : Type (max u w) :=
  (ω : Ω) → (S ω → ℂ) → ℂ

/-- A linear combination with complex weights determined by the draw. -/
def complexWeighting {Ω : Type u} {S : Ω → Type w} [∀ ω, Fintype (S ω)]
    (w : (ω : Ω) → S ω → ℂ) : ComplexMethod S :=
  fun ω y => ∑ l, w ω l * y l

/-- Squared error averaged over draws. The target uses ordinary multiplication,
so conjugation in a Fourier target is included in its coefficients. -/
def complexSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (Q : ComplexMethod S)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => ‖Q ω (fun l => x (J ω l)) - ∑ i, b ω i * x i‖ ^ 2

/-- The feasible populations whose squared moduli belong to `D`. -/
def complexSquaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℂ) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

end WeightedMeans.Statistics.Estimation
