module

public import WeightedMeans.Foundations.Decision.Expectation
public import WeightedMeans.Foundations.Probability.Uniform
public import WeightedMeans.Foundations.Probability.Vector
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! # Statements: weighted sums of a random part of unknown numbers

Some numbers `x i` are fixed and unknown. A random draw shows a part of them. The law of the draw is
known and does not depend on the numbers. Wanted is a linear function of all numbers, for example
their mean. A *method* is any function of the draw and of the seen numbers. A *weighting* is a
weighted sum of the seen numbers, with weights that depend only on the draw. The error is the mean
squared error over the draw.

The numbers are known to lie in a set `squaresIn D`: the list of their squares lies in a convex and
compact set `D`. A bound on each number, a bound on the sum of their squares and every combination
of such bounds have this form.

* `WeightingFloor`: every covariance matrix gives a floor for the error of all methods.
* `WeightingReachesResidual`: for some covariance matrix a weighting reaches this floor up to the
  factor `π / 2`.
* `WeightingWithinHalfPi`: the worst error of the best weighting is at most `π / 2` times the worst
  error of every method.
* `WeightingWithinHalfPiOutcomes`: the same if the numbers are the means of random outcomes, and
  only single outcomes are seen.
* `WeightingHalfPiIsSharp`: no factor below `π / 2` is enough, not even for the plain mean.
* `WeightingHalfPiIsSharpOutcomes`: the same if only random outcomes are seen, any number of them
  for each drawn unit.
-/

namespace WeightedMeans.Statistics.Estimation

open Matrix WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability Real

universe u v

noncomputable section

/-- A **method**: any function of the draw `ω` and of the numbers seen in this draw. The type `S ω`
lists what is seen. -/
abbrev Method {Ω : Type u} (S : Ω → Type v) : Type (max u v) := (ω : Ω) → (S ω → ℝ) → ℝ

/-- A **weighting**: the weighted sum of the seen numbers. The weights depend only on the draw. -/
def weighting {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℝ) :
    Method S :=
  fun ω y => ∑ j, w ω j * y j

/-- The mean squared error of a method `Q` when the numbers are `x`. The draw `ω` has probability
`p ω`. It shows `x j` for all `j` in `A ω`, and `∑ i, b ω i * x i` is wanted. -/
def samplingError {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ)
    (A : Ω → Finset ι) (b : Ω → ι → ℝ) (Q : Method fun ω => ↥(A ω)) (x : ι → ℝ) : ℝ :=
  expectation p fun ω => (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2

/-- The mean squared error of the best linear prediction. Let `x` be random with mean zero and
covariance matrix `M`. The value is the smallest mean of `(∑ i ∈ s, w i * x i - ∑ i, b i * x i) ^ 2`
over all weights `w`. -/
def linearResidual {ι : Type v} [Fintype ι] (M : Matrix ι ι ℝ) (s : Finset ι) (b : ι → ℝ) : ℝ :=
  ⨅ w : ι → ℝ, ((s : Set ι).indicator w - b) ⬝ᵥ M *ᵥ ((s : Set ι).indicator w - b)

/-- All lists of numbers whose squares lie in `D`. -/
def squaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℝ) := {x | (fun i => x i ^ 2) ∈ D}

/-- **A floor for every method.** Take any covariance matrix `M` and any method. For some numbers
`x` with `x i ^ 2 = M i i` the error of the method is at least `2 / π` times the error of the best
linear prediction under `M`. -/
def WeightingFloor : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (b : Ω → ι → ℝ), IsProbVec p → ∀ M : Matrix ι ι ℝ, M.PosSemidef →
      ∀ Q : Method fun ω => ↥(A ω), ∃ x : ι → ℝ, (∀ i, x i ^ 2 = M i i) ∧
        2 / π * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤ samplingError p A b Q x

/-- **A weighting that is as good as linear prediction.** Suppose the squares of the numbers lie in
a convex and compact set `D`. Then there are a weighting and a covariance matrix `M` with diagonal
in `D` such that the error of the weighting is never larger than the error of the best linear
prediction under `M`. -/
def WeightingReachesResidual : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D →
      (squaresIn D).Nonempty → ∃ (w : (ω : Ω) → A ω → ℝ) (M : Matrix ι ι ℝ),
        M.PosSemidef ∧ M.diag ∈ D ∧ ∀ y ∈ squaresIn D, samplingError p A b (weighting w) y ≤
          expectation p fun ω => linearResidual M (A ω) (b ω)

/-- **The best weighting is within a factor `π / 2` of every method.** Suppose the squares of the
numbers lie in a convex and compact set `D`. Then there are weights such that every method `Q` has
some numbers `x` with this property: for all numbers `y` the error of the weighting at `y` is at
most `π / 2` times the error of `Q` at `x`. -/
def WeightingWithinHalfPi : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D →
      (squaresIn D).Nonempty → ∃ w : (ω : Ω) → A ω → ℝ, ∀ Q : Method fun ω => ↥(A ω),
        ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
          samplingError p A b (weighting w) y ≤ π / 2 * samplingError p A b Q x

universe w

open MeasureTheory in
/-- The mean squared error of a method that sees random outcomes. The outcomes of `i` have the
unknown law `P i`. The draw `ω` has probability `p ω` and names a list of indices `J ω l`, in which
an index may occur several times. For every place `l` of the list one outcome with the law
`P (J ω l)` is seen, and all these outcomes are independent. Wanted is the combination of the means
of the laws with the coefficients `b ω`. -/
def outcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S)
    (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2 ∂Measure.pi fun l => P (J ω l)

open MeasureTheory in
/-- All lists of probability laws on the line whose second moments form a list in `D`. -/
def outcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    (fun i => ∫ t, t ^ 2 ∂P i) ∈ D}

/-- **The factor `π / 2` for random outcomes.** The numbers are the means of random outcomes with
unknown laws. The second moments of these laws form a list in a convex and compact set `D`. Only
single outcomes are seen. Then there are weights such that every method `Q` has some laws `P` with
this property: whatever the laws `P'` are, the error of the weighting is at most `π / 2` times the
error of `Q` at `P`. Each law of `P` has two values `a` and `-a` only, so the error of `Q` at `P` is
a finite sum. -/
def WeightingWithinHalfPiOutcomes : Prop :=
  ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty → ∃ w : (ω : Ω) → S ω → ℝ,
        ∀ Q : Method S, ∃ P ∈ outcomeLaws D, (∀ i, ∃ a, P i {a, -a} = 1) ∧
          ∀ P' ∈ outcomeLaws D,
            outcomeError p J b (weighting w) P' ≤ π / 2 * outcomeError p J b Q P

/-- **The factor `π / 2` cannot be lowered**, not even for the plain mean of numbers between `-1`
and `1`. For every `c` below `π / 2` there are a finite population, a random draw and a method `Q`
with this property: every weighting has some numbers `x` at which its error is larger than `c` times
the error of `Q` at any numbers `y`. -/
def WeightingHalfPiIsSharp : Prop :=
  ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (p : Ω → ℝ) (A : Ω → Finset ι)
    (Q : Method fun ω => ↥(A ω)), IsProbVec p ∧ ∀ w : (ω : Ω) → A ω → ℝ,
      ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
        c * samplingError p A (fun _ => uniformVec ι) Q y <
          samplingError p A (fun _ => uniformVec ι) (weighting w) x

/-- **The factor `π / 2` cannot be lowered if only random outcomes are seen**, not even for the
plain mean and for outcomes between `-1` and `1`. For every `c` below `π / 2` there are a finite
population and a random draw that serve for every number `k` of outcomes per drawn unit. Some method
`Q` uses these outcomes so well that every weighting of them has the following property. For some
laws `P` on the two values `1` and `-1` its error is larger than `c` times the error of `Q` at any
laws `P'`. -/
def WeightingHalfPiIsSharpOutcomes : Prop :=
  ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (p : Ω → ℝ) (A : Ω → Finset ι),
    IsProbVec p ∧ ∀ k : ℕ, 0 < k → ∃ Q : Method fun ω => ↥(A ω) × Fin k,
      ∀ w : (ω : Ω) → A ω × Fin k → ℝ, ∃ P : ι → MeasureTheory.Measure ℝ,
        (∀ i, MeasureTheory.IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
          ∀ P' : ι → MeasureTheory.Measure ℝ,
            (∀ i, MeasureTheory.IsProbabilityMeasure (P' i) ∧ ∀ᵐ t ∂P' i, |t| ≤ 1) →
              c * outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P' <
                outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) (weighting w) P

end

end WeightedMeans.Statistics.Estimation
