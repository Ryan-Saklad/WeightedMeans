module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Uniform
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-! # Linear estimation when each observed unit is a Euclidean vector

A draw reveals every coordinate of each selected vector and asks for a real
linear combination of the population vectors. The same scalar weights apply
to every output coordinate. The loss is the squared Euclidean norm.

The rank-dependent constant also occurs in the positive semidefinite
Grothendieck inequality of Briët, de Oliveira Filho and Vallentin (2010,
Theorem 1). Here it bounds a comparison between statistical procedures.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory ProbabilityTheory WeightedMeans.Foundations.Decision
open WeightedMeans.Foundations.Probability

universe u v

/-- A population unit contributes an entire vector. -/
abbrev Score (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Expected length of a standard Gaussian vector. -/
def chiMean (k : ℕ) : ℝ := ∫ g, ‖g‖ ∂stdGaussian (Score k)

/-- The fraction of the optimal linear risk forced on every method. -/
def efficiency (k : ℕ) : ℝ := chiMean k ^ 2 / k

/-- An arbitrary function of the draw and the observed vectors. -/
abbrev Method (k : ℕ) {Ω : Type u} (S : Ω → Type v) : Type (max u v) :=
  (ω : Ω) → (S ω → Score k) → Score k

/-- One scalar per observed unit, shared across output coordinates. -/
def weighting (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (w : (ω : Ω) → S ω → ℝ) : Method k S :=
  fun ω y => ∑ j, w ω j • y j

/-- A more general affine rule may mix coordinates of each observed vector. -/
def affineEstimate (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (z : Ω → Score k) (W : (ω : Ω) → S ω → Score k →ₗ[ℝ] Score k) : Method k S :=
  fun ω y => z ω + ∑ j, W ω j (y j)

/-- Squared Euclidean error averaged over draws, at a fixed population. -/
def error (k : ℕ) {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (Q : Method k fun ω => ↥(A ω)) (x : ι → Score k) : ℝ :=
  expectation p fun ω => ‖Q ω (fun j => x j) - ∑ i, b ω i • x i‖ ^ 2

/-- Admissible populations are determined by their vector of squared lengths. -/
def feasible (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Score k) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

end WeightedMeans.Statistics.Estimation.EuclideanMean
