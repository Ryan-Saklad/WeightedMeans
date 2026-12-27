module

public import WeightedMeans.Statistics.Estimation.WeightingStatement

@[expose] public section

/-! # Linear and affine estimation of a vector under a quadratic loss

A finite draw determines the observed coordinates, the target matrix and
the positive semidefinite matrix measuring the error. There is one adverse
input for all coordinates of the output. In the outcome model, its laws have
two-point support, so every method has a well-defined error there. On the
other side of the comparison the linear rule is tested against all product
laws whose second moments have the stated upper bounds.

Chen, Valiant and Valiant, *Worst-case analysis for randomly collected
data* (NeurIPS 2020, arXiv:1911.03605, discussion after Fact 1), ask the
scalar question for estimating a mean under random missingness. For vector
targets under a fixed Gaussian observation model see Juditsky and
Nemirovski, *Near-optimality of linear recovery in Gaussian observation
scheme under squared Euclidean loss* (2018, arXiv:1602.01355, Theorem 2.1).
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability

universe u v w z

noncomputable section

/-- An arbitrary vector estimate based on the draw and its observed values. -/
abbrev VectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℝ) → κ → ℝ

/-- The weight matrix acts on the observed values only. -/
def vectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => W ω *ᵥ y

/-- A matrix of weights and a vector of intercepts, both fixed by the draw. -/
def affineWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => c ω + W ω *ᵥ y

/-- Expected quadratic loss for estimating `B ω *ᵥ x` from the entries in `A ω`. -/
def vectorSamplingError {Ω : Type u} {ι : Type v} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (A : Ω → Finset ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (x : ι → ℝ) : ℝ :=
  expectation p fun ω =>
    let e := Q ω (fun j => x j) - B ω *ᵥ x
    e ⬝ᵥ L ω *ᵥ e

/-- Expected quadratic loss for independent observations with repeated indices allowed.
The target uses the means of the outcome laws. -/
def vectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

/-- Outcome laws with second moments bounded coordinatewise by some member of `D`. -/
def outcomeLawsBelow {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    ∃ d ∈ D, ∀ i, ∫ t, t ^ 2 ∂P i ≤ d i}

/-- One family of adverse laws supported on `±a i`, with the squares of the
amplitudes in `D`. A zero amplitude gives a one-point law. -/
def twoPointOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | P ∈ outcomeLaws D ∧ ∃ a ∈ squaresIn D, ∀ i, P i {a i, -a i} = 1}

/-- The admissible set translated by the known vector `x₀`. -/
def shiftedSquaresIn {ι : Type v} (x₀ : ι → ℝ) (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x - x₀ ∈ squaresIn D}

/-- Outcome error at a known shift. The laws `P` govern the centered variables.
Each observation and each target mean is shifted by the corresponding entry of `x₀`. -/
def shiftedVectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (x₀ : ι → ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω (y + fun j => x₀ (J ω j)) - B ω *ᵥ ((fun i => ∫ t, t ∂P i) + x₀)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

/-- One vector weighting is within the factor `π / 2` of every method.
The adverse vector can depend on the method, and works for all allowed
inputs to the weighting at once. Singular and zero losses are included. -/
def VectorWeightingWithinHalfPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {κ : Type z} [Fintype Ω] [Fintype ι] [Fintype κ]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
    Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, ∀ Q : VectorMethod (fun ω => ↥(A ω)) κ,
      ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
        vectorSamplingError p A B L (vectorWeighting W) y ≤ π / 2 * vectorSamplingError p A B L Q x

/-- Linear estimation from independent outcomes with a single family of
two-point adverse laws for all output coordinates. -/
def VectorWeightingWithinHalfPiOutcomes : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
    Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ W : (ω : Ω) → Matrix κ (S ω) ℝ, ∀ Q : VectorMethod S κ,
      ∃ P ∈ twoPointOutcomeLaws D, ∀ P' ∈ outcomeLawsBelow D,
        vectorOutcomeError p J B L (vectorWeighting W) P' ≤ π / 2 * vectorOutcomeError p J B L Q P

/-- Affine estimation on a translated set of possible vectors. -/
def AffineWeightingWithinHalfPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {κ : Type z} [Fintype Ω] [Fintype ι] [Fintype κ]
    (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (x₀ : ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
    Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (A ω) ℝ),
      ∀ Q : VectorMethod (fun ω => ↥(A ω)) κ,
        ∃ x ∈ shiftedSquaresIn x₀ D, ∀ y ∈ shiftedSquaresIn x₀ D,
          vectorSamplingError p A B L (affineWeighting c W) y ≤ π / 2 * vectorSamplingError p A B L Q x

/-- Affine estimation from translated outcomes under second moment
bounds relative to the known shift. -/
def AffineWeightingWithinHalfPiOutcomes : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (x₀ : ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
    Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
    ∃ (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ), ∀ Q : VectorMethod S κ,
      ∃ P ∈ twoPointOutcomeLaws D, ∀ P' ∈ outcomeLawsBelow D,
        shiftedVectorOutcomeError p J B L x₀ (affineWeighting c W) P' ≤
          π / 2 * shiftedVectorOutcomeError p J B L x₀ Q P

end

end WeightedMeans.Statistics.Estimation
