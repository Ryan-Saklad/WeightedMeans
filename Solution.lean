module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.MetricSpace.Lipschitz
public import WeightedMeans.Statistics.Estimation.Examples.ThreePairs
public import WeightedMeans.Statistics.Estimation.WeightingAffineSharp
public import WeightedMeans.Statistics.Estimation.WeightingCertificate
public import WeightedMeans.Statistics.Estimation.WeightingClippedComparison
public import WeightedMeans.Statistics.Estimation.WeightingComplexSharp
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanChi
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanMomentSharp
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanOutcomeUpper
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanSharp
public import WeightedMeans.Statistics.Estimation.WeightingEuclideanUpper
public import WeightedMeans.Statistics.Estimation.WeightingHermitian
public import WeightedMeans.Statistics.Estimation.WeightingIsEnough
public import WeightedMeans.Statistics.Estimation.WeightingMeanSharp
public import WeightedMeans.Statistics.Estimation.WeightingMomentSharp
public import WeightedMeans.Statistics.Estimation.WeightingOutcomeCertificate
public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
public import WeightedMeans.Statistics.Estimation.WeightingProgram
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerDesign
public import WeightedMeans.Statistics.Estimation.WeightingRepeatLowerSRS
public import WeightedMeans.Statistics.Estimation.WeightingSharp
public import WeightedMeans.Statistics.Estimation.WeightingVector

/-! # Solutions: how good are weighted means?

All definitions match `Challenge.lean` identically and are definitionally equal to the
corresponding definitions in `WeightedMeans.Statistics.Estimation`. -/

@[expose] public section

noncomputable section

namespace WeightedMeans.Main

open Filter Matrix MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ComplexOrder NNReal Topology

universe u v w z

/-! ## Common probability and real linear-estimation definitions -/

/-- Finite probability vector on `α`. -/
def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Finite expectation of `f` under weights `w`. -/
def expectation {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ a, w a * f a

/-- Uniform probability vector on a finite type `α`. -/
def uniformVec (α : Type*) [Fintype α] : α → ℝ :=
  fun _ => 1 / (Fintype.card α : ℝ)

/-- Product probability vector of independent coordinates with laws `p i`. -/
def tensor {I : Type*} {V : I → Type*} [Fintype I] (p : (i : I) → V i → ℝ) (r : ∀ i, V i) : ℝ :=
  ∏ i, p i (r i)

/-- Sign of a bit in a ring `R`: `true ↦ 1`, `false ↦ -1`. -/
def boolSign {R : Type*} [Ring R] (b : Bool) : R :=
  if b then 1 else -1

/-- Arbitrary estimator reading the draw `ω` and the observed real values `S ω → ℝ`. -/
abbrev Method {Ω : Type u} (S : Ω → Type v) : Type (max u v) :=
  (ω : Ω) → (S ω → ℝ) → ℝ

/-- Linear weighting with draw-dependent weights `w`. -/
def weighting {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℝ) :
    Method S :=
  fun ω y => ∑ j, w ω j * y j

/-- Mean squared error of `Q` for exact real observations on `A ω` and target `∑ i, b ω i * x i`. -/
def samplingError {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ)
    (A : Ω → Finset ι) (b : Ω → ι → ℝ) (Q : Method fun ω => ↥(A ω)) (x : ι → ℝ) : ℝ :=
  expectation p fun ω => (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2

/-- Best linear prediction MSE for target `b` from observed coordinates `s` under covariance `M`. -/
def linearResidual {ι : Type v} [Fintype ι] (M : Matrix ι ι ℝ) (s : Finset ι) (b : ι → ℝ) : ℝ :=
  ⨅ w : ι → ℝ, ((s : Set ι).indicator w - b) ⬝ᵥ M *ᵥ ((s : Set ι).indicator w - b)

/-- Expected covariance MSE of draw-dependent weights `W` under covariance `M`. -/
def weightingForm {Ω : Type u} {κ : Type v} [Fintype Ω] [Fintype κ] (p : Ω → ℝ)
    (A : Ω → Finset κ) (b W : Ω → κ → ℝ) (M : Matrix κ κ ℝ) : ℝ :=
  expectation p fun ω =>
    ((A ω : Set κ).indicator (W ω) - b ω) ⬝ᵥ M *ᵥ ((A ω : Set κ).indicator (W ω) - b ω)

/-- Populations whose coordinate squares lie in `D`. -/
def squaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | (fun i => x i ^ 2) ∈ D}

/-- Mean squared error of `Q` under independent random outcomes `P (J ω l)`. -/
def outcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S)
    (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2 ∂Measure.pi fun l => P (J ω l)

/-- Independent real probability laws whose second moments belong to `D`. -/
def outcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    (fun i => ∫ t, t ^ 2 ∂P i) ∈ D}

/-- Independent real probability laws whose second moments are bounded above by some `d ∈ D`. -/
def outcomeLawsBelow {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    ∃ d ∈ D, ∀ i, ∫ t, t ^ 2 ∂P i ≤ d i}

/-- Two-point signed outcome laws supported on `±a i` with `(a i ^ 2) ∈ D`. -/
def twoPointOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | P ∈ outcomeLaws D ∧ ∃ a ∈ squaresIn D, ∀ i, P i {a i, -a i} = 1}

/-- Integrability of the squared outcome loss on every draw. -/
def IntegrableOutcomeLoss {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype ι]
    [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : Method S) (P : ι → Measure ℝ) : Prop :=
  ∀ ω, Integrable (fun y => (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2)
    (Measure.pi fun j => P (J ω j))

/-! ## Three-pair example and finite clipped comparison definitions -/

/-- Six units arranged as three pairs. -/
abbrev ThreePairsMember := Fin 3 × Bool

/-- Three independent coin flips, one per pair. -/
abbrev ThreePairsCoins := Bool × Bool × Bool

/-- Uniform law on three fair coins. -/
def threePairsFairCoins : ThreePairsCoins → ℝ := fun _ => 1 / 8

/-- Observed unit in each of the three pairs. -/
def threePairsShown (ω : ThreePairsCoins) : Finset ThreePairsMember :=
  {(0, ω.1), (1, ω.2.1), (2, ω.2.2)}

/-- Mean squared error for estimating the average of all six units in the three-pair experiment. -/
def threePairsError (Q : Method fun ω => ↥(threePairsShown ω)) (x : ThreePairsMember → ℝ) : ℝ :=
  samplingError threePairsFairCoins threePairsShown (fun _ _ => 1 / 6) Q x

/-- Boolean-cube design showing the entire `u ω.1 = false` face plus `m` random vertices on the
opposite face. -/
def seenHalf {r m : ℕ} (ω : Fin r × (Fin m → Fin r → Bool)) : Finset (Fin r → Bool) :=
  (Finset.univ.filter fun u => u ω.1 = false) ∪
    Finset.univ.image fun l => Function.update (ω.2 l) ω.1 true

/-- Scalar soft-thresholding operator moving `D` toward zero by `t`. -/
def towardsZero (t D : ℝ) : ℝ :=
  max (D - t) 0 + min (D + t) 0

/-- Soft-thresholding estimator on the Boolean-cube half-face design. -/
def halfMethod {r m : ℕ} (t : ℝ) :
    Method fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) :=
  fun ω y =>
    let low := expectation (uniformVec (Fin r → Bool)) fun u =>
      y ⟨Function.update u ω.1 false, Finset.mem_union_left _ (by simp)⟩
    let high := (∑ l, y ⟨Function.update (ω.2 l) ω.1 true,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩) / m
    low + towardsZero t ((high - low) / 2)

/-- Half the centered empirical average of `m` i.i.d. draws of `g` under `w`. -/
def halfSampleNoise {α : Type*} [Fintype α] (w g : α → ℝ) {m : ℕ} (z : Fin m → α) : ℝ :=
  ((∑ j, g (z j)) / m - expectation w g) / 2

/-- Uniform expected squared excess above threshold `t` for `m` i.i.d. draws in `[-1, 1]`. -/
def HalfSampleExcess (m : ℕ) (t B : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] {w : α → ℝ}, IsProbVec w → ∀ {g : α → ℝ},
    (∀ u, |g u| ≤ 1) →
    expectation (tensor fun _ : Fin m => w)
      (fun z => max (|halfSampleNoise w g z| - t) 0 ^ 2) ≤ B

/-- First-level Fourier cap at threshold `1/2` (Ky and Dang, technical supplement, Cor. III.2.2
at `p = 1/3`), isolated as an explicit hypothesis for finite clipped comparisons. -/
def LevelOneHalfCap (r : ℕ) : Prop :=
  ∀ x : (Fin r → Bool) → ℝ, (∀ u, |x u| ≤ 1) →
    (∀ i, |expectation (uniformVec _) (fun u => x u * boolSign (u i))| ≤ 1 / 2) →
    (∑ i : Fin r, (expectation (uniformVec _) (fun u => x u * boolSign (u i))) ^ 2) ≤ 3 / 4

/-- Concrete separation at fixed finite `(r, m)` beating every linear weighting by factor `C`. -/
def ClippedComparison {r m : ℕ}
    (A : Fin r × (Fin m → Fin r → Bool) → Finset (Fin r → Bool))
    (Q : Method fun ω => ↥(A ω)) (C : ℝ) : Prop :=
  ∀ w : (ω : Fin r × (Fin m → Fin r → Bool)) → A ω → ℝ,
    ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
      ∀ y : (Fin r → Bool) → ℝ, (∀ u, |y u| ≤ 1) →
        C * samplingError (uniformVec _) A (fun _ => uniformVec _) Q y <
          samplingError (uniformVec _) A (fun _ => uniformVec _) (weighting w) x

/-! ## Real vector targets and shifted centers -/

/-- Arbitrary real vector estimator. -/
abbrev VectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℝ) → κ → ℝ

/-- Real matrix linear weighting. -/
def vectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => W ω *ᵥ y

/-- Real affine estimator with draw-dependent intercept `c` and weight matrix `W`. -/
def affineWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => c ω + W ω *ᵥ y

/-- Expected quadratic loss for exact real observations and matrix target `B`. -/
def vectorSamplingError {Ω : Type u} {ι : Type v} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (A : Ω → Finset ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (x : ι → ℝ) : ℝ :=
  expectation p fun ω =>
    let e := Q ω (fun j => x j) - B ω *ᵥ x
    e ⬝ᵥ L ω *ᵥ e

/-- Expected quadratic loss for independent real outcomes and matrix target `B`. -/
def vectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

/-- Populations whose shifted coordinate squares around `x₀` lie in `D`. -/
def shiftedSquaresIn {ι : Type v} (x₀ : ι → ℝ) (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x - x₀ ∈ squaresIn D}

/-- Expected quadratic loss for outcomes centered around a known shift `x₀`. -/
def shiftedVectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (x₀ : ι → ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω (y + fun j => x₀ (J ω j)) - B ω *ᵥ ((fun i => ∫ t, t ∂P i) + x₀)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

/-- Ordinary population mean represented as a `Unit × ι` target matrix. -/
def unitMeanTarget (ι : Type*) [Fintype ι] : Matrix Unit ι ℝ :=
  Matrix.of (fun _ => uniformVec ι)

/-! ## Complex Hermitian estimation and fourth-root Fourier design -/

/-- Arbitrary scalar complex estimator. -/
abbrev ComplexMethod {Ω : Type u} (S : Ω → Type w) : Type (max u w) :=
  (ω : Ω) → (S ω → ℂ) → ℂ

/-- Scalar complex linear weighting. -/
def complexWeighting {Ω : Type u} {S : Ω → Type w} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℂ) :
    ComplexMethod S :=
  fun ω y => ∑ l, w ω l * y l

/-- Mean squared error of a scalar complex estimator for exact observations. -/
def complexSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (Q : ComplexMethod S)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => ‖Q ω (fun l => x (J ω l)) - ∑ i, b ω i * x i‖ ^ 2

/-- Risk of a complex estimator of the unweighted population mean on observed sets `A ω`. -/
def complexMeanError {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (Q : ComplexMethod fun ω => ↥(A ω)) (x : ι → ℂ) : ℝ :=
  complexSamplingError p (S := fun ω => ↥(A ω)) (fun _ j => (j : ι))
    (fun _ i => (uniformVec ι i : ℂ)) Q x

/-- Complex populations whose squared moduli lie in `D`. -/
def complexSquaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℂ) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

/-- Finite-support laws on circles whose squared radii lie in `D`. -/
def finiteCircleLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set ℂ, F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

/-- Complex probability laws whose second moments are dominated by a vector in `D`. -/
def complexOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

/-- Arbitrary complex vector estimator. -/
abbrev ComplexVectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℂ) → (κ → ℂ)

/-- Complex matrix linear weighting. -/
def complexVectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℂ) : ComplexVectorMethod S κ :=
  fun ω y => W ω *ᵥ y

/-- Real value of the Hermitian quadratic loss `e* L e`. -/
def hermitianLoss {κ : Type z} [Fintype κ] (L : Matrix κ κ ℂ) (e : κ → ℂ) : ℝ :=
  (star e ⬝ᵥ L *ᵥ e).re

/-- Exact-observation error under draw-dependent Hermitian loss `L ω`. -/
def hermitianSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ) (Q : ComplexVectorMethod S κ)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => hermitianLoss (L ω) (Q ω (fun l => x (J ω l)) - B ω *ᵥ x)

/-- Independent-outcome error under draw-dependent Hermitian loss `L ω`. -/
def hermitianOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ)
    (Q : ComplexVectorMethod S κ) (P : ι → Measure ℂ) : ℝ :=
  expectation p fun ω => ∫ y, hermitianLoss (L ω)
    (Q ω y - B ω *ᵥ fun i => ∫ t, t ∂P i) ∂Measure.pi fun l => P (J ω l)

/-- Two independent signs encoding each coordinate in `{1, i, -1, -i}^r`. -/
abbrev FourierCube (r : ℕ) := (Fin r × Bool) → Bool

/-- Draw selecting one requested Fourier coordinate and `m` sample points with replacement. -/
abbrev FourierDraw (r m : ℕ) := Fin r × (Fin m → FourierCube r)

/-- Fourth root of unity at coordinate `j` of `u`. -/
def fourierLetter {r : ℕ} (u : FourierCube r) (j : Fin r) : ℂ :=
  ⟨(boolSign (u (j, false)) + boolSign (u (j, true))) / 2,
   (boolSign (u (j, false)) - boolSign (u (j, true))) / 2⟩

/-- Target coefficient for the `j`th first-level Fourier character. -/
def fourierCoeff {r : ℕ} (j : Fin r) (u : FourierCube r) : ℂ :=
  (uniformVec (FourierCube r) u : ℂ) * conj (fourierLetter u j)

/-- Radial soft-thresholding operator on `ℂ`. -/
def complexSoft (t : ℝ) (d : ℂ) : ℂ :=
  if ‖d‖ ≤ t then 0 else ((1 - t / ‖d‖ : ℝ) : ℂ) * d

/-- Empirical Fourier estimate from `m` sampled values. -/
def fourierEmpirical {r m : ℕ} (ω : FourierDraw r m) (y : Fin m → ℂ) : ℂ :=
  (∑ l, y l * conj (fourierLetter (ω.2 l) ω.1)) / (m : ℂ)

/-- Radial soft-thresholding method on the fourth-root Fourier design. -/
def fourierThresholdMethod {r m : ℕ} (t : ℝ) : ComplexMethod (fun _ : FourierDraw r m => Fin m) :=
  fun ω y => complexSoft t (fourierEmpirical ω y)

/-- Risk on the fourth-root Fourier design. -/
def fourierRisk {r m : ℕ} (p : FourierDraw r m → ℝ)
    (Q : ComplexMethod (fun _ : FourierDraw r m => Fin m)) (x : FourierCube r → ℂ) : ℝ :=
  complexSamplingError p (S := fun _ => Fin m) (fun ω => ω.2) (fun ω => fourierCoeff ω.1) Q x

/-! ## Euclidean vector readings -/

/-- `k`-dimensional Euclidean score vector. -/
abbrev Score (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Expected Euclidean norm of a standard `k`-dimensional Gaussian vector. -/
def chiMean (k : ℕ) : ℝ :=
  ∫ g, ‖g‖ ∂stdGaussian (Score k)

/-- Exact Euclidean linear-estimation efficiency `(𝔼‖g‖)² / k`. -/
def efficiency (k : ℕ) : ℝ :=
  chiMean k ^ 2 / k

/-- Arbitrary estimator for `k`-dimensional Euclidean vector readings. -/
abbrev EuclideanMethod (k : ℕ) {Ω : Type u} (S : Ω → Type v) : Type (max u v) :=
  (ω : Ω) → (S ω → Score k) → Score k

/-- Scalar linear weighting shared across all `k` coordinates. -/
def euclideanWeighting (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (w : (ω : Ω) → S ω → ℝ) : EuclideanMethod k S :=
  fun ω y => ∑ j, w ω j • y j

/-- General affine matrix rule mixing coordinates of observed vectors. -/
def affineEstimate (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (z : Ω → Score k) (W : (ω : Ω) → S ω → Score k →ₗ[ℝ] Score k) : EuclideanMethod k S :=
  fun ω y => z ω + ∑ j, W ω j (y j)

/-- Squared Euclidean error averaged over draws. -/
def euclideanError (k : ℕ) {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (Q : EuclideanMethod k fun ω => ↥(A ω)) (x : ι → Score k) : ℝ :=
  expectation p fun ω => ‖Q ω (fun j => x j) - ∑ i, b ω i • x i‖ ^ 2

/-- Vector populations whose squared norms lie in `D`. -/
def euclideanFeasible (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Score k) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

/-- Bochner mean vectors of Euclidean outcome laws. -/
def euclideanMeans (k : ℕ) {ι : Type v} (P : ι → Measure (Score k)) (i : ι) : Score k :=
  ∫ x, x ∂P i

/-- Squared Euclidean error for independent vector outcomes. -/
def euclideanOutcomeError (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (Q : EuclideanMethod k S) (P : ι → Measure (Score k)) : ℝ :=
  expectation p fun ω =>
    ∫ y, ‖Q ω y - ∑ i, b ω i • euclideanMeans k P i‖ ^ 2 ∂Measure.pi fun l => P (J ω l)

/-- Finite-support vector laws on spheres whose squared radii lie in `D`. -/
def finiteSphereLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set (Score k), F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

/-- Vector probability laws whose squared norms have expectations bounded by a vector in `D`. -/
def euclideanOutcomeLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

/-- Integrability of the squared Euclidean outcome loss on every draw. -/
def IntegrableEuclideanOutcomeLoss (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype ι] [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : EuclideanMethod k S) (P : ι → Measure (Score k)) : Prop :=
  ∀ ω, Integrable (fun y => ‖Q ω y - ∑ i, b ω i • euclideanMeans k P i‖ ^ 2)
    (Measure.pi fun l => P (J ω l))

/-- Fixed uniform-design sharpness gap for independent Euclidean outcomes with unit second moments,
simultaneously across all positive repetition counts `m > 0`. -/
def EuclideanMomentGap (k : ℕ) {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (A : Ω → Finset ι) (c : ℝ) : Prop :=
  let p := uniformVec Ω
  let b := fun _ : Ω => uniformVec ι
  IsProbVec p ∧ IsProbVec (uniformVec ι) ∧
  ∃ (E : ℝ) (e : Score k), 0 < E ∧ ‖e‖ = 1 ∧
    ∀ m : ℕ, 0 < m → ∃ Q : EuclideanMethod k (fun ω => ↥(A ω) × Fin m),
      (∀ ω, LipschitzWith 3 (Q ω)) ∧
      (∀ P ∈ euclideanOutcomeLaws k {fun _ : ι => 1},
        IntegrableEuclideanOutcomeLoss k (fun _ j => (j.1 : ι)) b Q P ∧
        euclideanOutcomeError k p (fun _ j => (j.1 : ι)) b Q P ≤ E) ∧
      ∀ (z : Ω → Score k) (W : (ω : Ω) → ↥(A ω) × Fin m → Score k →ₗ[ℝ] Score k),
        ∃ a : ι → ℝ, (∀ i, |a i| = 1) ∧
          max c 0 * E < euclideanOutcomeError k p (fun _ j => (j.1 : ι)) b
            (affineEstimate k z W) (fun i => Measure.dirac (a i • e))

/-! ## Expected-budget sampling and diagonal certificate definitions -/

/-- A fixed-size sampling design matching the first two moments of every sample mean under SRS. -/
def RepeatSamplingMoments {N : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ)
    (A : Ω → Finset (Fin N)) (m : ℕ) : Prop :=
  (∀ ω, (A ω).card = m) ∧ ∀ x : Fin N → ℝ,
    let μ := expectation (uniformVec _) x
    let Y := fun ω => ∑ i : ↥(A ω), 1 / (m : ℝ) * x i
    expectation p Y = μ ∧
    expectation p (fun ω => (Y ω - μ) ^ 2) =
      (N - m : ℝ) / (m * (N - 1 : ℝ)) *
        (expectation (uniformVec _) (fun i => x i ^ 2) - μ ^ 2)

/-- Matching shrunken-average upper bounds and all-estimator lower bounds for exact and repeated
readings in a finite population of size `N`. -/
def RepeatPopulationRates {N : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ)
    (A : Ω → Finset (Fin N)) (m k : ℕ) : Prop :=
  let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
  let β := 1 / ((m : ℝ) * k)
  let v := Real.sqrt α
  let σ := Real.sqrt (max α β)
  let b := fun (_ : Ω) => uniformVec (Fin N)
  let J : (ω : Ω) → ↥(A ω) × Fin k → Fin N := fun _ l => l.1
  (∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) →
    samplingError p A b (weighting fun _ _ => (1 / (1 + v)) / m) x ≤ (v / (1 + v)) ^ 2) ∧
  (∀ Q : Method fun ω => ↥(A ω), ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
    (v / (1 + v)) ^ 2 ≤ samplingError p A b Q x) ∧
  (∀ P : Fin N → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧
      Integrable (fun t => t ^ 2) (P i) ∧ (∫ t, t ^ 2 ∂P i) ≤ 1) →
    outcomeError p J b (weighting fun _ _ => (1 / (1 + σ)) / ((m : ℝ) * k)) P ≤
      (σ / (1 + σ)) ^ 2) ∧
  (∀ Q : Method fun ω => ↥(A ω) × Fin k,
    ∃ P : Fin N → Measure ℝ, (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
      (σ / (1 + σ)) ^ 2 ≤ outcomeError p J b Q P)

/-- Expected outer product of the residual weight vector `r ω`. -/
def residualGram {Ω : Type u} {ι : Type v} [Fintype Ω] (p : Ω → ℝ) (r : Ω → ι → ℝ) :
    Matrix ι ι ℝ :=
  ∑ ω, p ω • vecMulVec (r ω) (r ω)

/-- Residual weight vector for repeated-slot observations after aggregating weights per unit. -/
def outcomeResidual {Ω : Type u} {ι : Type v} {S : Ω → Type w} [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (w : (ω : Ω) → S ω → ℝ) (ω : Ω) (i : ι) : ℝ :=
  (∑ l, if J ω l = i then w ω l else 0) - b ω i

/-- Expected sum of squared weights assigned to outcomes at site `i`. -/
def outcomeLoad {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (w : (ω : Ω) → S ω → ℝ) (i : ι) : ℝ :=
  expectation p fun ω => ∑ l, if J ω l = i then w ω l ^ 2 else 0

/-- Diagonal certificate dominating noise load `n` and the residual Gram matrix in PSD order. -/
def IsWeightCertificate {Ω : Type u} {ι : Type v} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (r : Ω → ι → ℝ) (n l : ι → ℝ) : Prop :=
  n ≤ l ∧ (diagonal l - residualGram p r).PosSemidef

/-- Optimal diagonal certificate `l` attaining its saddle point on `d ∈ D`. -/
def IsOptimalWeightCertificate {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (D : Set (ι → ℝ)) (p : Ω → ℝ) (r : Ω → ι → ℝ) (n l d : ι → ℝ) : Prop :=
  IsWeightCertificate p r n l ∧ d ∈ D ∧
    (∀ a ∈ D, l ⬝ᵥ a ≤ l ⬝ᵥ d) ∧
    ∀ k, IsWeightCertificate p r n k → l ⬝ᵥ d ≤ k ⬝ᵥ d

/-! ## Principal theorem proofs -/

/-- Exact three-pair minimax values and strict separation `> 1.069` (Section 1 & Appendix E). -/
theorem three_pairs_exact_bounds :
    (∃ w : (ω : ThreePairsCoins) → threePairsShown ω → ℝ, ∀ x : ThreePairsMember → ℝ,
      (∀ i, |x i| ≤ 1) → threePairsError (weighting w) x ≤ (2 - √3) / 2) ∧
    (∀ w : (ω : ThreePairsCoins) → threePairsShown ω → ℝ, ∃ x : ThreePairsMember → ℝ,
      (∀ i, |x i| ≤ 1) ∧ (2 - √3) / 2 ≤ threePairsError (weighting w) x) ∧
    (∃ Q : Method fun ω => ↥(threePairsShown ω), ∀ x : ThreePairsMember → ℝ,
      (∀ i, |x i| ≤ 1) → threePairsError Q x ≤ (21 - 4 * √17) / 36) ∧
    (∀ Q : Method fun ω => ↥(threePairsShown ω), ∃ x : ThreePairsMember → ℝ,
      (∀ i, |x i| ≤ 1) ∧ (21 - 4 * √17) / 36 ≤ threePairsError Q x) ∧
    (∃ Q : Method fun ω => ↥(threePairsShown ω),
      ∀ w : (ω : ThreePairsCoins) → threePairsShown ω → ℝ, ∃ x : ThreePairsMember → ℝ,
        (∀ i, |x i| ≤ 1) ∧ ∀ y : ThreePairsMember → ℝ, (∀ i, |y i| ≤ 1) →
          1.069 * threePairsError Q y < threePairsError (weighting w) x) :=
  ⟨WeightedMeans.Statistics.Estimation.Examples.ThreePairs.weighting_error_le,
   WeightedMeans.Statistics.Estimation.Examples.ThreePairs.le_weighting_error,
   WeightedMeans.Statistics.Estimation.Examples.ThreePairs.method_error_le,
   WeightedMeans.Statistics.Estimation.Examples.ThreePairs.le_method_error,
   WeightedMeans.Statistics.Estimation.Examples.ThreePairs.exists_method_beating_every_weighting⟩

/-- Real comparison for exact readings (Theorem 1(a)). -/
theorem weighting_within_half_pi :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D →
        (squaresIn D).Nonempty → ∃ w : (ω : Ω) → A ω → ℝ, ∀ Q : Method fun ω => ↥(A ω),
          ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
            samplingError p A b (weighting w) y ≤ π / 2 * samplingError p A b Q x :=
  WeightedMeans.Statistics.Estimation.weightingWithinHalfPi.{u, v}

/-- Real comparison for independent outcomes with dominated second moments (Theorem 1(b)). -/
theorem weighting_within_half_pi_outcomes :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p →
        Convex ℝ D → IsCompact D → (squaresIn D).Nonempty → ∃ w : (ω : Ω) → S ω → ℝ,
          ∀ Q : Method S, ∃ P ∈ twoPointOutcomeLaws D,
            ∀ P' ∈ outcomeLawsBelow D,
              outcomeError p J b (weighting w) P' ≤ π / 2 * outcomeError p J b Q P := by
  intro Ω ι S _ _ _ p J b D hp cD kD ne
  obtain ⟨w, hw⟩ := WeightedMeans.Statistics.Estimation.exists_weights_of_second_moments_le.{u, v, w}
    hp J b cD kD ne
  refine ⟨w, fun Q => ?_⟩
  obtain ⟨P, hP, two, bound⟩ := hw Q
  choose a ha using two
  have hsq : (fun i => a i ^ 2) = fun i => ∫ t, t ^ 2 ∂P i := by
    funext i
    have := (hP.1 i).1
    have hmem : ∀ᵐ t ∂P i, t ∈ ({a i, -a i} : Set ℝ) :=
      (mem_ae_iff_prob_eq_one (by measurability : MeasurableSet ({a i, -a i} : Set ℝ))).2 (ha i)
    calc a i ^ 2 = ∫ _ : ℝ, a i ^ 2 ∂P i := by simp
      _ = ∫ t, t ^ 2 ∂P i := integral_congr_ae (hmem.mono fun t ht => by
          rcases ht with rfl | ht
          · rfl
          · rw [Set.mem_singleton_iff] at ht
            simp [ht])
  refine ⟨P, ⟨hP, a, ?_, ha⟩, fun P' ⟨hP', d, hd, hle⟩ => bound P' hP' d hd hle⟩
  change (fun i => a i ^ 2) ∈ D
  rw [hsq]
  exact hP.2

/-- Residual lower bound (Theorem 7, Appendix A). -/
theorem weighting_floor :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ), IsProbVec p → ∀ M : Matrix ι ι ℝ, M.PosSemidef →
        ∀ Q : Method fun ω => ↥(A ω), ∃ x : ι → ℝ, (∀ i, x i ^ 2 = M i i) ∧
          2 / π * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤
            samplingError p A b Q x :=
  WeightedMeans.Statistics.Estimation.weightingFloor.{u, v}

/-- Uniform weights matching linear prediction (Theorem 8, Appendix A). -/
theorem exists_weights_le_linear_residual :
    ∀ {Ω : Type u} {κ : Type v} [Fintype Ω] [Fintype κ] {p : Ω → ℝ}, (∀ ω, 0 ≤ p ω) →
      ∀ {S : Set (Matrix κ κ ℝ)}, S.Nonempty → Convex ℝ S → IsCompact S →
        (∀ M ∈ S, M.PosSemidef) → ∀ (A : Ω → Finset κ) (b : Ω → κ → ℝ),
          ∃ W, ∃ M₀ ∈ S, ∀ M ∈ S, weightingForm p A b W M ≤
            expectation p fun ω => linearResidual M₀ (A ω) (b ω) := by
  intro Ω κ _ _ p hp S ne cS kS psd A b
  exact WeightedMeans.Statistics.Estimation.exists_weights_le_linearResidual.{u, v}
    hp ne cS kS psd A b

/-- Sharpness for the ordinary mean (Theorem 2(a)). -/
theorem weighting_half_pi_is_sharp :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (p : Ω → ℝ) (A : Ω → Finset ι)
      (Q : Method fun ω => ↥(A ω)), IsProbVec p ∧ ∀ w : (ω : Ω) → A ω → ℝ,
        ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
          c * samplingError p A (fun _ => uniformVec ι) Q y <
            samplingError p A (fun _ => uniformVec ι) (weighting w) x :=
  WeightedMeans.Statistics.Estimation.weightingHalfPiIsSharp

/-- Sharpness for bounded independent outcomes (Theorem 2(b)). -/
theorem weighting_half_pi_is_sharp_outcomes :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (p : Ω → ℝ) (A : Ω → Finset ι),
      IsProbVec p ∧ ∀ k : ℕ, 0 < k → ∃ Q : Method fun ω => ↥(A ω) × Fin k,
        (∀ ω, Continuous (Q ω)) ∧
        (∀ P' : ι → Measure ℝ,
          (∀ i, IsProbabilityMeasure (P' i) ∧ ∀ᵐ t ∂P' i, |t| ≤ 1) →
            IntegrableOutcomeLoss (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P') ∧
        ∀ w : (ω : Ω) → A ω × Fin k → ℝ, ∃ P : ι → Measure ℝ,
          (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
            ∀ P' : ι → Measure ℝ,
              (∀ i, IsProbabilityMeasure (P' i) ∧ ∀ᵐ t ∂P' i, |t| ≤ 1) →
                c * outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P' <
                  outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) (weighting w) P := by
  intro c hc
  obtain ⟨Ω, ι, _, _, p, A, E, hp, hE, hk⟩ :=
    WeightedMeans.Statistics.Estimation.affineWeightingHalfPiIsSharpMoments c hc
  refine ⟨Ω, ι, inferInstance, inferInstance, p, A, hp, fun k hk0 => ?_⟩
  obtain ⟨Q, hQcont, hQbd, hQlow⟩ := hk k hk0
  have hmem : ∀ P' : ι → Measure ℝ,
      (∀ i, IsProbabilityMeasure (P' i) ∧ ∀ᵐ t ∂P' i, |t| ≤ 1) →
      P' ∈ outcomeLawsBelow {fun _ : ι => 1} := by
    intro P' hP'
    refine ⟨fun i => ⟨(hP' i).1, ?_⟩, fun _ => 1, Set.mem_singleton _, fun i => ?_⟩
    · have := (hP' i).1
      refine Integrable.of_bound (by fun_prop) 1 ((hP' i).2.mono fun t ht => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      nlinarith [abs_le.mp ht]
    · have := (hP' i).1
      calc ∫ t, t ^ 2 ∂P' i ≤ ∫ _ : ℝ, (1 : ℝ) ∂P' i := by
            refine integral_mono_ae
              (Integrable.of_bound (by fun_prop) 1 ((hP' i).2.mono fun t ht => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; nlinarith [abs_le.mp ht]))
              (integrable_const 1) ((hP' i).2.mono fun t ht => by nlinarith [abs_le.mp ht])
        _ = 1 := by simp
  refine ⟨Q, hQcont, fun P' hP' => (hQbd P' (hmem P' hP')).1, fun w => ?_⟩
  obtain ⟨x, hx, hlt⟩ := hQlow (fun _ => 0) w
  refine ⟨fun i => Measure.dirac (x i), fun i => ⟨inferInstance, ?_⟩, fun P' hP' => ?_⟩
  · rw [Measure.dirac_apply' _ (by measurability)]
    have hx1 : x i ∈ ({1, -1} : Set ℝ) := by
      rcases eq_or_eq_neg_of_abs_eq (hx i) with h | h <;> simp [h]
    simp [hx1]
  · have h1 : c * outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P' ≤
        max c 0 * E := by
      calc c * outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P'
          ≤ max c 0 * outcomeError p (fun _ l => (l.1 : ι)) (fun _ => uniformVec ι) Q P' := by
            refine mul_le_mul_of_nonneg_right (le_max_left c 0) ?_
            exact WeightedMeans.Foundations.Decision.expectation_nonneg hp.1 fun ω =>
              integral_nonneg fun _ => sq_nonneg _
        _ ≤ max c 0 * E := mul_le_mul_of_nonneg_left (hQbd P' (hmem P' hP')).2 (le_max_right c 0)
    simp only [zero_add] at hlt
    exact lt_of_le_of_lt h1 hlt

/-- Affine sharpness for exact readings (Theorem 2 & Appendix D.1). -/
theorem affine_weighting_half_pi_is_sharp :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
      (p : Ω → ℝ) (A : Ω → Finset ι) (Q : VectorMethod (fun ω => ↥(A ω)) Unit),
      IsProbVec p ∧ ∀ (a : Ω → Unit → ℝ) (W : (ω : Ω) → Matrix Unit (A ω) ℝ),
        ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
          c * vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1) Q y <
            vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1)
              (affineWeighting a W) x :=
  WeightedMeans.Statistics.Estimation.affineWeightingHalfPiIsSharp

/-- Affine sharpness for second-moment independent outcomes (Section 4, Table 1 & Appendix D.4). -/
theorem affine_weighting_half_pi_is_sharp_moments :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
      (p : Ω → ℝ) (A : Ω → Finset ι) (E : ℝ), IsProbVec p ∧ 0 < E ∧
      ∀ k : ℕ, 0 < k → ∃ Q : Method (fun ω => ↥(A ω) × Fin k),
        (∀ ω, Continuous (Q ω)) ∧
        (∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
          IntegrableOutcomeLoss (fun _ j => (j.1 : ι)) (fun _ => uniformVec ι) Q P ∧
          outcomeError p (fun _ j => (j.1 : ι)) (fun _ => uniformVec ι) Q P ≤ E) ∧
        ∀ (a : Ω → ℝ) (w : (ω : Ω) → ↥(A ω) × Fin k → ℝ),
          ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
            max c 0 * E < outcomeError p (fun _ j => (j.1 : ι)) (fun _ => uniformVec ι)
              (fun ω y => a ω + weighting w ω y) (fun i => Measure.dirac (x i)) :=
  WeightedMeans.Statistics.Estimation.affineWeightingHalfPiIsSharpMoments

/-- Finite clipped comparison at `r = 3249, m = 13` (Appendix C). -/
theorem clipped_comparison_3249 :
    LevelOneHalfCap 3249 →
      ClippedComparison (seenHalf (r := 3249) (m := 13)) (halfMethod (12 / 25)) 1.0021 :=
  WeightedMeans.Statistics.Estimation.clippedComparison_3249

/-- Finite clipped comparison at `r = 2500, m = 10` (Section 4 & Appendix C). -/
theorem clipped_comparison_2500 :
    LevelOneHalfCap 2500 → HalfSampleExcess 10 (237 / 500) (4 / 10 ^ 6) →
      ClippedComparison (seenHalf (r := 2500) (m := 10)) (halfMethod (237 / 500)) 1.001 :=
  WeightedMeans.Statistics.Estimation.clippedComparison_2500

/-- Several targets from exact scalar readings (Theorem 4). -/
theorem vector_weighting_within_half_pi :
    ∀ {Ω : Type u} {ι : Type v} {κ : Type z} [Fintype Ω] [Fintype ι] [Fintype κ]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, ∀ Q : VectorMethod (fun ω => ↥(A ω)) κ,
        ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
          vectorSamplingError p A B L (vectorWeighting W) y ≤
            π / 2 * vectorSamplingError p A B L Q x :=
  WeightedMeans.Statistics.Estimation.vectorWeightingWithinHalfPi.{u, v, z}

/-- Several targets from independent scalar outcomes (Theorem 4). -/
theorem vector_weighting_within_half_pi_outcomes :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ W : (ω : Ω) → Matrix κ (S ω) ℝ, ∀ Q : VectorMethod S κ,
        ∃ P ∈ twoPointOutcomeLaws D, ∀ P' ∈ outcomeLawsBelow D,
          vectorOutcomeError p J B L (vectorWeighting W) P' ≤
            π / 2 * vectorOutcomeError p J B L Q P :=
  WeightedMeans.Statistics.Estimation.vectorWeightingWithinHalfPiOutcomes.{u, v, w, z}

/-- Shifted center for exact scalar readings (Theorem 4). -/
theorem affine_weighting_within_half_pi :
    ∀ {Ω : Type u} {ι : Type v} {κ : Type z} [Fintype Ω] [Fintype ι] [Fintype κ]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (x₀ : ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (A ω) ℝ),
        ∀ Q : VectorMethod (fun ω => ↥(A ω)) κ,
          ∃ x ∈ shiftedSquaresIn x₀ D, ∀ y ∈ shiftedSquaresIn x₀ D,
            vectorSamplingError p A B L (affineWeighting c W) y ≤
              π / 2 * vectorSamplingError p A B L Q x :=
  WeightedMeans.Statistics.Estimation.affineWeightingWithinHalfPi.{u, v, z}

/-- Shifted center for independent scalar outcomes (Theorem 4). -/
theorem affine_weighting_within_half_pi_outcomes :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (x₀ : ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ), ∀ Q : VectorMethod S κ,
        ∃ P ∈ twoPointOutcomeLaws D, ∀ P' ∈ outcomeLawsBelow D,
          shiftedVectorOutcomeError p J B L x₀ (affineWeighting c W) P' ≤
            π / 2 * shiftedVectorOutcomeError p J B L x₀ Q P :=
  WeightedMeans.Statistics.Estimation.affineWeightingWithinHalfPiOutcomes.{u, v, w, z}

/-- Complex weights for exact readings (Theorem 5). -/
theorem hermitian_weighting_within_four_div_pi :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
      (L : Ω → Matrix κ κ ℂ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
        Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty →
          ∃ W : (ω : Ω) → Matrix κ (S ω) ℂ, ∀ (Q : ComplexVectorMethod S κ) (R : ℝ),
            (∀ x ∈ complexSquaresIn D, hermitianSamplingError p J B L Q x ≤ R) →
              ∀ x ∈ complexSquaresIn D,
                hermitianSamplingError p J B L (complexVectorWeighting W) x ≤ 4 / π * R :=
  WeightedMeans.Statistics.Estimation.hermitianWeightingWithinFourDivPi.{u, v, w, z}

/-- Complex weights for independent outcomes (Theorem 5). -/
theorem hermitian_weighting_outcomes_within_four_div_pi :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ)
      (L : Ω → Matrix κ κ ℂ) (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
        Convex ℝ D → IsCompact D → (complexSquaresIn D).Nonempty →
          ∃ W : (ω : Ω) → Matrix κ (S ω) ℂ, ∀ (Q : ComplexVectorMethod S κ) (R : ℝ),
            (∀ P ∈ finiteCircleLaws D, hermitianOutcomeError p J B L Q P ≤ R) →
              ∀ P ∈ complexOutcomeLaws D,
                hermitianOutcomeError p J B L (complexVectorWeighting W) P ≤ 4 / π * R :=
  WeightedMeans.Statistics.Estimation.hermitianWeightingOutcomesWithinFourDivPi.{u, v, w, z}

/-- Simultaneous real and complex sharpness (Theorem 5). -/
theorem simultaneous_mean_sharp :
    ∀ c d : ℝ, c < π / 2 → d < 4 / π →
      ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (A : Ω → Finset ι)
        (Q : Method fun ω => ↥(A ω)) (T : ComplexMethod fun ω => ↥(A ω)) (L R C : ℝ),
        IsProbVec (uniformVec Ω) ∧ IsProbVec (uniformVec ι) ∧
        0 < L ∧ 0 ≤ R ∧ 0 ≤ C ∧ max c 0 * R < L ∧ max d 0 * C < L ∧
        (∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
          samplingError (uniformVec Ω) A (fun _ => uniformVec ι) Q y ≤ R) ∧
        (∀ y : ι → ℂ, (∀ i, ‖y i‖ ≤ 1) → complexMeanError (uniformVec Ω) A T y ≤ C) ∧
        (∀ w : (ω : Ω) → A ω → ℝ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
          L ≤ samplingError (uniformVec Ω) A (fun _ => uniformVec ι) (weighting w) x) ∧
        ∀ w : (ω : Ω) → A ω → ℂ, ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧
          L ≤ complexMeanError (uniformVec Ω) A (complexWeighting w) (fun i => (x i : ℂ)) :=
  WeightedMeans.Statistics.Estimation.simultaneousMeanSharp

/-- Complex fourth-root Fourier sharpness (Theorem 5 & Appendix D.5). -/
theorem complex_fourier_sharp :
    ∀ c : ℝ, c < 4 / π →
      ∃ n : ℕ, 0 < n ∧
        let r := n ^ 8
        let m := n ^ 4
        let p := uniformVec (FourierDraw r m)
        ∃ B : ℝ, 0 ≤ B ∧
          (∀ x : FourierCube r → ℂ, (∀ u, ‖x u‖ ≤ 1) →
            fourierRisk p (fourierThresholdMethod (1 / (n : ℝ))) x ≤ B) ∧
          ∀ w : FourierDraw r m → Fin m → ℂ, ∃ x : FourierCube r → ℂ, (∀ u, ‖x u‖ = 1) ∧
            max c 0 * B < fourierRisk p (complexWeighting w) x :=
  WeightedMeans.Statistics.Estimation.ComplexFourier.sharp

/-- One system of weights in every dimension for exact readings (Theorem 6). -/
theorem euclidean_simultaneous_comparison :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ k : ℕ, 0 < k →
        ∀ (Q : EuclideanMethod k fun ω => ↥(A ω)) (R : ℝ),
          (∀ x ∈ euclideanFeasible k D, euclideanError k p A b Q x ≤ R) →
          ∀ x ∈ euclideanFeasible k D,
            efficiency k * euclideanError k p A b (euclideanWeighting k w) x ≤ R :=
  WeightedMeans.Statistics.Estimation.EuclideanMean.simultaneousComparison.{u, v}

/-- One system of weights in every dimension for independent outcomes (Theorem 6). -/
theorem euclidean_simultaneous_outcome_comparison :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
      (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ w : (ω : Ω) → S ω → ℝ, ∀ k : ℕ, 0 < k → ∀ (Q : EuclideanMethod k S) (R : ℝ),
        (∀ P ∈ finiteSphereLaws k D, euclideanOutcomeError k p J b Q P ≤ R) →
        ∀ P ∈ euclideanOutcomeLaws k D,
          efficiency k * euclideanOutcomeError k p J b (euclideanWeighting k w) P ≤ R :=
  WeightedMeans.Statistics.Estimation.EuclideanMean.simultaneousOutcomeComparison.{u, v, w}

/-- Simultaneous Euclidean sharpness for exact readings (Theorem 6). -/
theorem euclidean_sharp :
    ∃ (Ω ι : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Fintype (ι n))
      (A : ∀ n, Ω n → Finset (ι n)),
      ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 1 / efficiency k →
        ∀ᶠ n : ℕ in atTop,
          let p := uniformVec (Ω n)
          let b := fun _ : Ω n => uniformVec (ι n)
          IsProbVec p ∧ IsProbVec (uniformVec (ι n)) ∧
          ∃ (Q : EuclideanMethod k fun ω => ↥(A n ω)) (B : ℝ) (e : Score k),
            0 < B ∧ ‖e‖ = 1 ∧ (∀ ω, LipschitzWith 3 (Q ω)) ∧
            (∀ x : ι n → Score k, (∀ u, ‖x u‖ ≤ 1) → euclideanError k p (A n) b Q x ≤ B) ∧
            ∀ (z : Ω n → Score k) (W : (ω : Ω n) → A n ω → Score k →ₗ[ℝ] Score k),
              ∃ a : ι n → ℝ, (∀ u, |a u| = 1) ∧
                max c 0 * B <
                  euclideanError k p (A n) b (affineEstimate k z W) (fun u => a u • e) :=
  WeightedMeans.Statistics.Estimation.EuclideanMean.sharp

/-- Simultaneous Euclidean sharpness for independent outcomes (Theorem 6 & Appendix D.4). -/
theorem euclidean_sharp_moments :
    ∃ (Ω ι : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Fintype (ι n))
      (A : ∀ n, Ω n → Finset (ι n)),
      ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 1 / efficiency k →
        ∀ᶠ n : ℕ in atTop, EuclideanMomentGap k (A n) c :=
  WeightedMeans.Statistics.Estimation.EuclideanMean.sharpMoments

/-- Classical low-dimensional Gaussian efficiencies (Section 7.3). -/
theorem euclidean_efficiency_low_dims : efficiency 1 = 2 / π ∧ efficiency 2 = π / 4 :=
  ⟨WeightedMeans.Statistics.Estimation.EuclideanMean.efficiency_one,
   WeightedMeans.Statistics.Estimation.EuclideanMean.efficiency_two⟩

/-- Dimension bounds and asymptotic limit of the Euclidean factor (Section 7.3 & Appendix D.4). -/
theorem euclidean_inverse_efficiency_tendsto_one :
    (∀ k : ℕ, 0 < k → 1 ≤ 1 / efficiency k ∧ 1 / efficiency k ≤ 1 + 1 / (k : ℝ)) ∧
    Tendsto (fun k => 1 / efficiency k) atTop (𝓝 1) := by
  have chi_sq_le (k : ℕ) : chiMean k ^ 2 ≤ (k : ℝ) := by
    have h1 := WeightedMeans.Foundations.Probability.integrable_norm_stdGaussian (E := Score k)
    have h2 := WeightedMeans.Foundations.Probability.integrable_norm_sq_stdGaussian (E := Score k)
    have hsq : ∫ g, ‖g‖ ^ 2 ∂stdGaussian (Score k) = (k : ℝ) := by
      simpa [Score, Fintype.card_fin] using
        WeightedMeans.Foundations.Probability.integral_norm_sq_stdGaussian_euclideanSpace (ι := Fin k)
    have hnonneg : 0 ≤ ∫ g, (‖g‖ - chiMean k) ^ 2 ∂stdGaussian (Score k) :=
      integral_nonneg fun _ => sq_nonneg _
    have h1' : Integrable (fun g : Score k => 2 * chiMean k * ‖g‖) (stdGaussian (Score k)) :=
      h1.const_mul (2 * chiMean k)
    have hsub : Integrable (fun g : Score k => ‖g‖ ^ 2 - 2 * chiMean k * ‖g‖)
        (stdGaussian (Score k)) := h2.sub h1'
    have hexpand : (fun g : Score k => (‖g‖ - chiMean k) ^ 2) =
        fun g => ‖g‖ ^ 2 - 2 * chiMean k * ‖g‖ + chiMean k ^ 2 := by
      funext g; ring
    rw [hexpand, integral_add hsub (integrable_const _), integral_sub h2 h1',
      integral_const_mul, hsq, integral_const, probReal_univ, one_smul] at hnonneg
    change 0 ≤ (k : ℝ) - 2 * chiMean k * chiMean k + chiMean k ^ 2 at hnonneg
    nlinarith
  have eff_le_one {k : ℕ} (hk : 0 < k) : efficiency k ≤ 1 := by
    rw [efficiency, div_le_one (by positivity)]
    exact chi_sq_le k
  have dim_div_le {k : ℕ} (hk : 0 < k) : (k : ℝ) / (k + 1) ≤ efficiency k := by
    have hrec : chiMean k * chiMean (k + 1) = (k : ℝ) :=
      WeightedMeans.Statistics.Estimation.EuclideanMean.chiMean_mul_succ hk
    have hnext : chiMean (k + 1) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) := chi_sq_le (k + 1)
    have hmul : (k : ℝ) ^ 2 ≤ chiMean k ^ 2 * ((k : ℝ) + 1) := by
      have hsq : chiMean k ^ 2 * chiMean (k + 1) ^ 2 = (k : ℝ) ^ 2 := by
        rw [← mul_pow, hrec]
      push_cast at hnext
      nlinarith [sq_nonneg (chiMean k)]
    rw [efficiency, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have bounds (k : ℕ) (hk : 0 < k) :
      1 ≤ 1 / efficiency k ∧ 1 / efficiency k ≤ 1 + 1 / (k : ℝ) := by
    have hpos : 0 < efficiency k :=
      WeightedMeans.Statistics.Estimation.EuclideanMean.efficiency_pos hk
    refine ⟨(one_le_div hpos).2 (eff_le_one hk), ?_⟩
    calc 1 / efficiency k ≤ 1 / ((k : ℝ) / (k + 1)) :=
          one_div_le_one_div_of_le (by positivity) (dim_div_le hk)
      _ = 1 + 1 / (k : ℝ) := by field_simp
  refine ⟨bounds, ?_⟩
  have heff : Tendsto efficiency atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_natCast_div_add_atTop (1 : ℝ))
      tendsto_const_nhds ((eventually_gt_atTop 0).mono fun _ hk => dim_div_le hk)
      ((eventually_gt_atTop 0).mono fun _ hk => eff_le_one hk)
  simpa only [one_div, inv_one] using heff.inv₀ one_ne_zero

/-- Simple random sampling minimax risks (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_srs :
    ∀ {N m k : ℕ}, 1 < N → 0 < m → ∀ hm : m ≤ N, 0 < k →
      let A := fun ω : Equiv.Perm (Fin N) =>
        (Finset.univ.map (Fin.castLEEmb hm)).map ω.symm.toEmbedding
      RepeatSamplingMoments (uniformVec _) A m ∧ RepeatPopulationRates (uniformVec _) A m k :=
  WeightedMeans.Statistics.Estimation.weightingRepeatLowerSRS

/-- Balanced fixed-size sampling minimax risks (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_balanced :
    ∀ {N m k : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
      1 < N → 0 < m → m ≤ N → 0 < k → IsProbVec p → RepeatSamplingMoments p A m →
        RepeatPopulationRates p A m k :=
  WeightedMeans.Statistics.Estimation.weightingRepeatLowerBalanced.{u}

/-- Expected-site minimax lower bound for exact readings (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_expected_exact :
    ∀ {N m : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
      1 < N → 0 < m → m ≤ N → IsProbVec p → expectation p (fun ω => ((A ω).card : ℝ)) ≤ m →
        let v := Real.sqrt ((N - m : ℝ) / (m * (N - 1 : ℝ)))
        ∀ Q : Method fun ω => ↥(A ω), ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
          (v / (1 + v)) ^ 2 ≤ samplingError p A (fun _ => uniformVec (Fin N)) Q x :=
  WeightedMeans.Statistics.Estimation.weightingRepeatLowerExpectedExact.{u}

/-- Expected-budget minimax lower bound for independent readings (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_expected_readings :
    ∀ {N m k : ℕ} {Ω : Type u} {S : Ω → Type w} [Fintype Ω] [∀ ω, Fintype (S ω)]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → Fin N), 1 < N → 0 < m → m ≤ N → 0 < k →
        IsProbVec p → expectation p (fun ω => ((Finset.univ.image (J ω)).card : ℝ)) ≤ m →
        expectation p (fun ω => (Fintype.card (S ω) : ℝ)) ≤ (m : ℝ) * k →
        let α := (N - m : ℝ) / (m * (N - 1 : ℝ))
        let σ := Real.sqrt (max α (1 / ((m : ℝ) * k)))
        ∀ Q : Method S, ∃ P : Fin N → Measure ℝ,
          (∀ i, IsProbabilityMeasure (P i) ∧ P i {1, -1} = 1) ∧
          (σ / (1 + σ)) ^ 2 ≤ outcomeError p J (fun _ => uniformVec (Fin N)) Q P :=
  WeightedMeans.Statistics.Estimation.weightingRepeatLowerExpectedReadings.{u, w}

/-- Characterization of diagonal certificates (Section 6, eq. (3)). -/
theorem is_weight_certificate_iff :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      {p : Ω → ℝ} {r : Ω → ι → ℝ} {n l : ι → ℝ}, IsProbVec p →
      (IsWeightCertificate p r n l ↔
        n ≤ l ∧ ∀ x : ι → ℝ, (expectation p fun ω => (r ω ⬝ᵥ x) ^ 2) ≤ ∑ i, l i * (x i) ^ 2) :=
  fun hp => WeightedMeans.Statistics.Estimation.isWeightCertificate_iff.{u, v} hp

/-- Diagonal certificates for fixed exact-reading weights (Theorem 14, Appendix E). -/
theorem weighting_certificate :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b W : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
      let r := fun ω => (A ω : Set ι).indicator (W ω) - b ω
      ∃ (M : Matrix ι ι ℝ) (l : ι → ℝ), M.PosSemidef ∧
        IsOptimalWeightCertificate D p r 0 l M.diag ∧
        (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) = l ⬝ᵥ M.diag ∧
        (∀ N : Matrix ι ι ℝ, N.PosSemidef → N.diag ∈ D →
          (expectation p fun ω => r ω ⬝ᵥ N *ᵥ r ω) ≤ l ⬝ᵥ M.diag) ∧
        ∀ x ∈ squaresIn D,
          samplingError p A b (weighting fun ω j => W ω j) x ≤ l ⬝ᵥ M.diag :=
  WeightedMeans.Statistics.Estimation.weightingCertificate.{u, v}

/-- Diagonal certificates for fixed independent-outcome weights (Theorem 14, Appendix E). -/
theorem weighting_outcome_certificate :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
      (w : (ω : Ω) → S ω → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
      let r := outcomeResidual J b w
      let n := outcomeLoad p J w
      let cost := fun (M : Matrix ι ι ℝ) (d : ι → ℝ) =>
        (expectation p fun ω => r ω ⬝ᵥ M *ᵥ r ω) + n ⬝ᵥ (d - M.diag)
      ∃ (M : Matrix ι ι ℝ) (d l : ι → ℝ), M.PosSemidef ∧ M.diag ≤ d ∧
        IsOptimalWeightCertificate D p r n l d ∧ cost M d = l ⬝ᵥ d ∧
        (∀ N : Matrix ι ι ℝ, N.PosSemidef → ∀ a ∈ D, N.diag ≤ a → cost N a ≤ l ⬝ᵥ d) ∧
        ∀ P : ι → Measure ℝ,
          (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) →
          ∀ a ∈ D, (∀ i, ∫ t, t ^ 2 ∂P i ≤ a i) → outcomeError p J b (weighting w) P ≤ l ⬝ᵥ d :=
  WeightedMeans.Statistics.Estimation.weightingOutcomeCertificate.{u, v, w}

/-- Joint optimization of exact-reading weights and diagonal certificates (Theorem 14, Appendix E). -/
theorem weighting_program :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
      let r := fun (W : Ω → ι → ℝ) ω => (A ω : Set ι).indicator (W ω) - b ω
      let R := fun M => expectation p fun ω => linearResidual M (A ω) (b ω)
      ∃ (W : Ω → ι → ℝ) (M : Matrix ι ι ℝ) (l : ι → ℝ), M.PosSemidef ∧
        IsOptimalWeightCertificate D p (r W) 0 l M.diag ∧ R M = l ⬝ᵥ M.diag ∧
        (∀ N : Matrix ι ι ℝ, N.PosSemidef → N.diag ∈ D → R N ≤ l ⬝ᵥ M.diag) ∧
        ∀ W' k, IsWeightCertificate p (r W') 0 k → l ⬝ᵥ M.diag ≤ k ⬝ᵥ M.diag :=
  WeightedMeans.Statistics.Estimation.weightingProgram.{u, v}

/-- Joint optimization of independent-outcome weights and diagonal certificates (Theorem 14,
Appendix E). -/
theorem weighting_outcome_program :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
      (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D → (∃ d ∈ D, ∀ i, 0 < d i) →
      let r := outcomeResidual J b
      let n := outcomeLoad p J
      let cost := fun w (M : Matrix ι ι ℝ) (d : ι → ℝ) =>
        (expectation p fun ω => r w ω ⬝ᵥ M *ᵥ r w ω) + n w ⬝ᵥ (d - M.diag)
      ∃ (w : (ω : Ω) → S ω → ℝ) (M : Matrix ι ι ℝ) (d l : ι → ℝ),
        M.PosSemidef ∧ M.diag ≤ d ∧ IsOptimalWeightCertificate D p (r w) (n w) l d ∧
        cost w M d = l ⬝ᵥ d ∧ (∀ w', l ⬝ᵥ d ≤ cost w' M d) ∧
        (∀ N : Matrix ι ι ℝ, N.PosSemidef → ∀ a ∈ D, N.diag ≤ a → cost w N a ≤ l ⬝ᵥ d) ∧
        ∀ w' k, IsWeightCertificate p (r w') (n w') k → l ⬝ᵥ d ≤ k ⬝ᵥ d :=
  WeightedMeans.Statistics.Estimation.weightingOutcomeProgram.{u, v, w}

end WeightedMeans.Main
