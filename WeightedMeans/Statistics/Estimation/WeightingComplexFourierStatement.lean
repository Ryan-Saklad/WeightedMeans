module

public import WeightedMeans.Statistics.Estimation.WeightingComplexStatement
public import WeightedMeans.Foundations.Choice.BitSign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # A finite Fourier design for complex linear estimation

The population is indexed by vectors of fourth roots of unity. A draw asks for
one Fourier coefficient and observes a list of sampled entries with replacement.
The comparison method shrinks the empirical coefficient radially toward zero.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.ComplexFourier

open WeightedMeans.Foundations.Choice (boolSign)
open WeightedMeans.Foundations.Probability (uniformVec IsProbVec)
open Real
open scoped ComplexConjugate

/-- Two independent signs represent each of the four phases. -/
abbrev Cube (r : ℕ) := (Fin r × Bool) → Bool

/-- The requested coefficient and the sample locations. -/
abbrev Draw (r m : ℕ) := Fin r × (Fin m → Cube r)

variable {r m : ℕ}

/-- Each coordinate is one of `1, -1, i, -i`, with all four equally likely. -/
def letter (u : Cube r) (j : Fin r) : ℂ :=
  ⟨(boolSign (u (j, false)) + boolSign (u (j, true))) / 2,
   (boolSign (u (j, false)) - boolSign (u (j, true))) / 2⟩

/-- The target is a uniform average against the conjugate of the requested letter. -/
def coefficient (j : Fin r) (u : Cube r) : ℂ :=
  (uniformVec (Cube r) u : ℂ) * conj (letter u j)

def target (x : Cube r → ℂ) (j : Fin r) : ℂ := ∑ u, coefficient j u * x u

/-- Radial soft thresholding. -/
def soft (t : ℝ) (d : ℂ) : ℂ :=
  if ‖d‖ ≤ t then 0 else ((1 - t / ‖d‖ : ℝ) : ℂ) * d

/-- The mean of the observed values against the requested character. -/
def empirical (ω : Draw r m) (y : Fin m → ℂ) : ℂ :=
  (∑ l, y l * conj (letter (ω.2 l) ω.1)) / (m : ℂ)

def thresholdMethod (t : ℝ) : ComplexMethod (fun _ : Draw r m => Fin m) :=
  fun ω y => soft t (empirical ω y)

/-- Risk for a specified law on the requests and sample lists. The locations in
the list can repeat, including when the requested target is fixed. -/
def risk (p : Draw r m → ℝ) (Q : ComplexMethod (fun _ : Draw r m => Fin m))
    (x : Cube r → ℂ) : ℝ :=
  complexSamplingError p (S := fun _ => Fin m) (fun ω => ω.2) (fun ω => coefficient ω.1) Q x

/-- A worst-case lower bound valid for every law on the same draw space. -/
def LinearLower : Prop :=
  ∀ (r m : ℕ), 0 < r → m ≤ 4 ^ r →
    ∀ (p : Draw r m → ℝ), IsProbVec p → ∀ w : Draw r m → Fin m → ℂ,
      ∃ x : Cube r → ℂ, (∀ u, ‖x u‖ = 1) ∧
        (1 - (m : ℝ) / 4 ^ r) ^ 2 / (√r + √m) ^ 2 ≤ risk p (complexWeighting w) x

/-- The uniform draw gives a nonlinear comparator with an explicit risk bound. -/
def ThresholdUpper : Prop :=
  ∀ (r m : ℕ), 0 < r → 0 < m → ∀ t : ℝ, 0 ≤ t →
    ∀ x : Cube r → ℂ, (∀ u, ‖x u‖ ≤ 1) →
      r * risk (uniformVec (Draw r m)) (thresholdMethod t) x ≤
        π / 4 + 2 * π * t + 16 * r * exp (-(m : ℝ) * t ^ 2 / 4)

/-- Every factor below `4 / π` fails, with a common risk bound for the comparison
method and a unit-modulus witness for each weighting. The design has `4 ^ r` population
entries and draws exactly `√r` entries with replacement. -/
def Sharp : Prop :=
  ∀ c : ℝ, c < 4 / π →
    ∃ n : ℕ, 0 < n ∧
      let r := n ^ 8
      let m := n ^ 4
      let p := uniformVec (Draw r m)
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ x : Cube r → ℂ, (∀ u, ‖x u‖ ≤ 1) →
          risk p (thresholdMethod (1 / (n : ℝ))) x ≤ B) ∧
        ∀ w : Draw r m → Fin m → ℂ, ∃ x : Cube r → ℂ, (∀ u, ‖x u‖ = 1) ∧
          max c 0 * B < risk p (complexWeighting w) x

end WeightedMeans.Statistics.Estimation.ComplexFourier
