module

public import WeightedMeans.Statistics.Estimation.WeightingStatement
public import WeightedMeans.Foundations.Choice.BitSign
public import WeightedMeans.Foundations.Probability.Uniform
public import WeightedMeans.Foundations.Probability.Product

@[expose] public noncomputable section

/-! # Finite error comparison for thresholding on the sign cube -/

namespace WeightedMeans.Statistics.Estimation

open Finset Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Choice

/-- Finite-law oracle bound for a scalar rule with threshold t. The first
branch retains the squared risk at zero, and the second costs only the
variance and the square of the threshold. -/
def ThresholdRisk (S : ℝ → ℝ → ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] {w : α → ℝ}, IsProbVec w →
    ∀ {z : α → ℝ}, expectation w z = 0 → ∀ {t : ℝ}, 0 ≤ t → ∀ e : ℝ,
      expectation w (fun a => (S t (e + z a) - e) ^ 2) ≤
        min (e ^ 2 + expectation w (fun a => max (|z a| - t) 0 ^ 2))
          (t ^ 2 + expectation w (fun a => z a ^ 2))

/-- Centered average of scores in a unit-length interval when |g| ≤ 1. -/
def halfSampleNoise {α : Type*} [Fintype α] (w g : α → ℝ) {m : ℕ} (z : Fin m → α) : ℝ :=
  ((∑ j, g (z j)) / m - expectation w g) / 2

/-- A uniform expected squared excess for independent draws with replacement. -/
def HalfSampleExcess (m : ℕ) (t B : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] {w : α → ℝ}, IsProbVec w → ∀ {g : α → ℝ},
    (∀ u, |g u| ≤ 1) →
    expectation (tensor fun _ : Fin m => w)
      (fun z => max (|halfSampleNoise w g z| - t) 0 ^ 2) ≤ B

/-- The special case of Ky and Dang, technical supplement, Corollary III.2.2
at p = 1/3 used by the finite comparison. Only a hypothesis here. -/
def LevelOneHalfCap (r : ℕ) : Prop :=
  ∀ x : (Fin r → Bool) → ℝ, (∀ u, |x u| ≤ 1) →
    (∀ i, |expectation (uniformVec _) (fun u => x u * boolSign (u i))| ≤ 1 / 2) →
    (∑ i : Fin r, (expectation (uniformVec _) (fun u => x u * boolSign (u i))) ^ 2) ≤ 3 / 4

/-- A concrete method at fixed finite sizes beats every competing
weighting by a factor C. For each weighting one sign population
suffices against the method's risk at all populations in the cube. -/
def ClippedComparison {r m : ℕ}
    (A : Fin r × (Fin m → Fin r → Bool) → Finset (Fin r → Bool))
    (Q : Method fun ω => ↥(A ω)) (C : ℝ) : Prop :=
  ∀ w : (ω : Fin r × (Fin m → Fin r → Bool)) → A ω → ℝ,
    ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
      ∀ y : (Fin r → Bool) → ℝ, (∀ u, |y u| ≤ 1) →
        C * samplingError (uniformVec _) A (fun _ => uniformVec _) Q y <
          samplingError (uniformVec _) A (fun _ => uniformVec _) (weighting w) x

end WeightedMeans.Statistics.Estimation
