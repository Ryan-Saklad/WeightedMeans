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

/-! # How good are weighted means?

Self-contained Mathlib-only statements of the 34 principal theorems: exact three-pair minimax
bounds (Section 1, Appendix E), real `π / 2` comparisons and covariance minimax theorems
(Theorem 1(a)-(b), Theorems 7-8), real ordinary-mean, affine, and second-moment sharpness plus
conditional finite clipped comparisons (Theorem 2(a)-(b), Section 4, Appendix C), vector targets
and shifted centers (Theorem 4), complex Hermitian `4 / π` comparisons and real/complex/Fourier
sharpness (Theorem 5, Appendix D.5), dimension-independent Euclidean comparisons, sharpness, and
Gaussian efficiencies (Theorem 6, Section 7.3, Appendix D.4), expected-budget sampling minimax
rates (Theorem 13, Appendix E), and diagonal certificates and saddle-point programs (Theorem 14,
Section 6, Appendix E). -/

@[expose] public section

noncomputable section

namespace WeightedMeans.Main

open Filter Matrix MeasureTheory ProbabilityTheory Real
open scoped ComplexConjugate ComplexOrder NNReal Topology

universe u v w z

/-! ## Common probability and real linear-estimation definitions -/

def IsProbVec {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

def expectation {α : Type*} [Fintype α] (w f : α → ℝ) : ℝ :=
  ∑ a, w a * f a

def uniformVec (α : Type*) [Fintype α] : α → ℝ :=
  fun _ => 1 / (Fintype.card α : ℝ)

def tensor {I : Type*} {V : I → Type*} [Fintype I] (p : (i : I) → V i → ℝ) (r : ∀ i, V i) : ℝ :=
  ∏ i, p i (r i)

def boolSign {R : Type*} [Ring R] (b : Bool) : R :=
  if b then 1 else -1

abbrev Method {Ω : Type u} (S : Ω → Type v) : Type (max u v) :=
  (ω : Ω) → (S ω → ℝ) → ℝ

def weighting {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℝ) :
    Method S :=
  fun ω y => ∑ j, w ω j * y j

def samplingError {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ)
    (A : Ω → Finset ι) (b : Ω → ι → ℝ) (Q : Method fun ω => ↥(A ω)) (x : ι → ℝ) : ℝ :=
  expectation p fun ω => (Q ω (fun j => x j) - ∑ i, b ω i * x i) ^ 2

def linearResidual {ι : Type v} [Fintype ι] (M : Matrix ι ι ℝ) (s : Finset ι) (b : ι → ℝ) : ℝ :=
  ⨅ w : ι → ℝ, ((s : Set ι).indicator w - b) ⬝ᵥ M *ᵥ ((s : Set ι).indicator w - b)

def weightingForm {Ω : Type u} {κ : Type v} [Fintype Ω] [Fintype κ] (p : Ω → ℝ)
    (A : Ω → Finset κ) (b W : Ω → κ → ℝ) (M : Matrix κ κ ℝ) : ℝ :=
  expectation p fun ω =>
    ((A ω : Set κ).indicator (W ω) - b ω) ⬝ᵥ M *ᵥ ((A ω : Set κ).indicator (W ω) - b ω)

def squaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | (fun i => x i ^ 2) ∈ D}

def outcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (Q : Method S)
    (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2 ∂Measure.pi fun l => P (J ω l)

def outcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    (fun i => ∫ t, t ^ 2 ∂P i) ∈ D}

def outcomeLawsBelow {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | (∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun t => t ^ 2) (P i)) ∧
    ∃ d ∈ D, ∀ i, ∫ t, t ^ 2 ∂P i ≤ d i}

def twoPointOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℝ) :=
  {P | P ∈ outcomeLaws D ∧ ∃ a ∈ squaresIn D, ∀ i, P i {a i, -a i} = 1}

def IntegrableOutcomeLoss {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype ι]
    [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : Method S) (P : ι → Measure ℝ) : Prop :=
  ∀ ω, Integrable (fun y => (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2)
    (Measure.pi fun j => P (J ω j))

/-! ## Three-pair example and finite clipped comparison definitions -/

abbrev ThreePairsMember := Fin 3 × Bool
abbrev ThreePairsCoins := Bool × Bool × Bool

def threePairsFairCoins : ThreePairsCoins → ℝ := fun _ => 1 / 8

def threePairsShown (ω : ThreePairsCoins) : Finset ThreePairsMember :=
  {(0, ω.1), (1, ω.2.1), (2, ω.2.2)}

def threePairsError (Q : Method fun ω => ↥(threePairsShown ω)) (x : ThreePairsMember → ℝ) : ℝ :=
  samplingError threePairsFairCoins threePairsShown (fun _ _ => 1 / 6) Q x

def seenHalf {r m : ℕ} (ω : Fin r × (Fin m → Fin r → Bool)) : Finset (Fin r → Bool) :=
  (Finset.univ.filter fun u => u ω.1 = false) ∪
    Finset.univ.image fun l => Function.update (ω.2 l) ω.1 true

def towardsZero (t D : ℝ) : ℝ :=
  max (D - t) 0 + min (D + t) 0

def halfMethod {r m : ℕ} (t : ℝ) :
    Method fun ω : Fin r × (Fin m → Fin r → Bool) => ↥(seenHalf ω) :=
  fun ω y =>
    let low := expectation (uniformVec (Fin r → Bool)) fun u =>
      y ⟨Function.update u ω.1 false, Finset.mem_union_left _ (by simp)⟩
    let high := (∑ l, y ⟨Function.update (ω.2 l) ω.1 true,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))⟩) / m
    low + towardsZero t ((high - low) / 2)

def halfSampleNoise {α : Type*} [Fintype α] (w g : α → ℝ) {m : ℕ} (z : Fin m → α) : ℝ :=
  ((∑ j, g (z j)) / m - expectation w g) / 2

def HalfSampleExcess (m : ℕ) (t B : ℝ) : Prop :=
  ∀ {α : Type} [Fintype α] {w : α → ℝ}, IsProbVec w → ∀ {g : α → ℝ}, (∀ u, |g u| ≤ 1) →
    expectation (tensor fun _ : Fin m => w)
      (fun z => max (|halfSampleNoise w g z| - t) 0 ^ 2) ≤ B

def LevelOneHalfCap (r : ℕ) : Prop :=
  ∀ x : (Fin r → Bool) → ℝ, (∀ u, |x u| ≤ 1) →
    (∀ i, |expectation (uniformVec _) (fun u => x u * boolSign (u i))| ≤ 1 / 2) →
    (∑ i : Fin r, (expectation (uniformVec _) (fun u => x u * boolSign (u i))) ^ 2) ≤ 3 / 4

def ClippedComparison {r m : ℕ}
    (A : Fin r × (Fin m → Fin r → Bool) → Finset (Fin r → Bool))
    (Q : Method fun ω => ↥(A ω)) (C : ℝ) : Prop :=
  ∀ w : (ω : Fin r × (Fin m → Fin r → Bool)) → A ω → ℝ,
    ∃ x : (Fin r → Bool) → ℝ, (∀ u, |x u| = 1) ∧
      ∀ y : (Fin r → Bool) → ℝ, (∀ u, |y u| ≤ 1) →
        C * samplingError (uniformVec _) A (fun _ => uniformVec _) Q y <
          samplingError (uniformVec _) A (fun _ => uniformVec _) (weighting w) x

/-! ## Real vector targets and shifted centers -/

abbrev VectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℝ) → κ → ℝ

def vectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => W ω *ᵥ y

def affineWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (c : Ω → κ → ℝ) (W : (ω : Ω) → Matrix κ (S ω) ℝ) : VectorMethod S κ :=
  fun ω y => c ω + W ω *ᵥ y

def vectorSamplingError {Ω : Type u} {ι : Type v} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (A : Ω → Finset ι)
    (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
    (Q : VectorMethod (fun ω => ↥(A ω)) κ) (x : ι → ℝ) : ℝ :=
  expectation p fun ω => let e := Q ω (fun j => x j) - B ω *ᵥ x; e ⬝ᵥ L ω *ᵥ e

def vectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω y - B ω *ᵥ (fun i => ∫ t, t ∂P i)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

def shiftedSquaresIn {ι : Type v} (x₀ : ι → ℝ) (D : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x - x₀ ∈ squaresIn D}

def shiftedVectorOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] [Fintype κ]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℝ)
    (L : Ω → Matrix κ κ ℝ) (x₀ : ι → ℝ) (Q : VectorMethod S κ) (P : ι → Measure ℝ) : ℝ :=
  expectation p fun ω =>
    ∫ y, (let e := Q ω (y + fun j => x₀ (J ω j)) - B ω *ᵥ ((fun i => ∫ t, t ∂P i) + x₀)
          e ⬝ᵥ L ω *ᵥ e) ∂Measure.pi fun j => P (J ω j)

def unitMeanTarget (ι : Type*) [Fintype ι] : Matrix Unit ι ℝ :=
  Matrix.of (fun _ => uniformVec ι)

/-! ## Complex Hermitian estimation and fourth-root Fourier design -/

abbrev ComplexMethod {Ω : Type u} (S : Ω → Type w) : Type (max u w) :=
  (ω : Ω) → (S ω → ℂ) → ℂ

def complexWeighting {Ω : Type u} {S : Ω → Type w} [∀ ω, Fintype (S ω)] (w : (ω : Ω) → S ω → ℂ) :
    ComplexMethod S :=
  fun ω y => ∑ l, w ω l * y l

def complexSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℂ) (Q : ComplexMethod S)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => ‖Q ω (fun l => x (J ω l)) - ∑ i, b ω i * x i‖ ^ 2

def complexMeanError {Ω ι : Type*} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
    (Q : ComplexMethod fun ω => ↥(A ω)) (x : ι → ℂ) : ℝ :=
  complexSamplingError p (S := fun ω => ↥(A ω)) (fun _ j => (j : ι))
    (fun _ i => (uniformVec ι i : ℂ)) Q x

def complexSquaresIn {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → ℂ) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

def finiteCircleLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set ℂ, F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

def complexOutcomeLaws {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure ℂ) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

abbrev ComplexVectorMethod {Ω : Type u} (S : Ω → Type w) (κ : Type z) :=
  (ω : Ω) → (S ω → ℂ) → (κ → ℂ)

def complexVectorWeighting {Ω : Type u} {S : Ω → Type w} {κ : Type z} [∀ ω, Fintype (S ω)]
    (W : (ω : Ω) → Matrix κ (S ω) ℂ) : ComplexVectorMethod S κ :=
  fun ω y => W ω *ᵥ y

def hermitianLoss {κ : Type z} [Fintype κ] (L : Matrix κ κ ℂ) (e : κ → ℂ) : ℝ :=
  (star e ⬝ᵥ L *ᵥ e).re

def hermitianSamplingError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ) (Q : ComplexVectorMethod S κ)
    (x : ι → ℂ) : ℝ :=
  expectation p fun ω => hermitianLoss (L ω) (Q ω (fun l => x (J ω l)) - B ω *ᵥ x)

def hermitianOutcomeError {Ω : Type u} {ι : Type v} {S : Ω → Type w} {κ : Type z}
    [Fintype Ω] [Fintype ι] [Fintype κ] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
    (J : (ω : Ω) → S ω → ι) (B : Ω → Matrix κ ι ℂ) (L : Ω → Matrix κ κ ℂ)
    (Q : ComplexVectorMethod S κ) (P : ι → Measure ℂ) : ℝ :=
  expectation p fun ω => ∫ y, hermitianLoss (L ω)
    (Q ω y - B ω *ᵥ fun i => ∫ t, t ∂P i) ∂Measure.pi fun l => P (J ω l)

abbrev FourierCube (r : ℕ) := (Fin r × Bool) → Bool
abbrev FourierDraw (r m : ℕ) := Fin r × (Fin m → FourierCube r)

def fourierLetter {r : ℕ} (u : FourierCube r) (j : Fin r) : ℂ :=
  ⟨(boolSign (u (j, false)) + boolSign (u (j, true))) / 2,
   (boolSign (u (j, false)) - boolSign (u (j, true))) / 2⟩

def fourierCoeff {r : ℕ} (j : Fin r) (u : FourierCube r) : ℂ :=
  (uniformVec (FourierCube r) u : ℂ) * conj (fourierLetter u j)

def complexSoft (t : ℝ) (d : ℂ) : ℂ :=
  if ‖d‖ ≤ t then 0 else ((1 - t / ‖d‖ : ℝ) : ℂ) * d

def fourierEmpirical {r m : ℕ} (ω : FourierDraw r m) (y : Fin m → ℂ) : ℂ :=
  (∑ l, y l * conj (fourierLetter (ω.2 l) ω.1)) / (m : ℂ)

def fourierThresholdMethod {r m : ℕ} (t : ℝ) : ComplexMethod (fun _ : FourierDraw r m => Fin m) :=
  fun ω y => complexSoft t (fourierEmpirical ω y)

def fourierRisk {r m : ℕ} (p : FourierDraw r m → ℝ)
    (Q : ComplexMethod (fun _ : FourierDraw r m => Fin m)) (x : FourierCube r → ℂ) : ℝ :=
  complexSamplingError p (S := fun _ => Fin m) (fun ω => ω.2) (fun ω => fourierCoeff ω.1) Q x

/-! ## Euclidean vector readings -/

abbrev Score (k : ℕ) := EuclideanSpace ℝ (Fin k)

def chiMean (k : ℕ) : ℝ := ∫ g, ‖g‖ ∂stdGaussian (Score k)

def efficiency (k : ℕ) : ℝ := chiMean k ^ 2 / k

abbrev EuclideanMethod (k : ℕ) {Ω : Type u} (S : Ω → Type v) : Type (max u v) :=
  (ω : Ω) → (S ω → Score k) → Score k

def euclideanWeighting (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (w : (ω : Ω) → S ω → ℝ) : EuclideanMethod k S :=
  fun ω y => ∑ j, w ω j • y j

def affineEstimate (k : ℕ) {Ω : Type u} {S : Ω → Type v} [∀ ω, Fintype (S ω)]
    (z : Ω → Score k) (W : (ω : Ω) → S ω → Score k →ₗ[ℝ] Score k) : EuclideanMethod k S :=
  fun ω y => z ω + ∑ j, W ω j (y j)

def euclideanError (k : ℕ) {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (Q : EuclideanMethod k fun ω => ↥(A ω)) (x : ι → Score k) : ℝ :=
  expectation p fun ω => ‖Q ω (fun j => x j) - ∑ i, b ω i • x i‖ ^ 2

def euclideanFeasible (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Score k) :=
  {x | (fun i => ‖x i‖ ^ 2) ∈ D}

def euclideanMeans (k : ℕ) {ι : Type v} (P : ι → Measure (Score k)) (i : ι) : Score k :=
  ∫ x, x ∂P i

def euclideanOutcomeError (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (b : Ω → ι → ℝ) (Q : EuclideanMethod k S) (P : ι → Measure (Score k)) : ℝ :=
  expectation p fun ω =>
    ∫ y, ‖Q ω y - ∑ i, b ω i • euclideanMeans k P i‖ ^ 2 ∂Measure.pi fun l => P (J ω l)

def finiteSphereLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧
    ∃ F : Set (Score k), F.Finite ∧ P i F = 1 ∧ ∀ z ∈ F, ‖z‖ ^ 2 = s i}

def euclideanOutcomeLaws (k : ℕ) {ι : Type v} (D : Set (ι → ℝ)) : Set (ι → Measure (Score k)) :=
  {P | ∃ s ∈ D, ∀ i, IsProbabilityMeasure (P i) ∧ Integrable (fun z => ‖z‖ ^ 2) (P i) ∧
    (∫ z, ‖z‖ ^ 2 ∂P i) ≤ s i}

def IntegrableEuclideanOutcomeLoss (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype ι] [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : EuclideanMethod k S) (P : ι → Measure (Score k)) : Prop :=
  ∀ ω, Integrable (fun y => ‖Q ω y - ∑ i, b ω i • euclideanMeans k P i‖ ^ 2)
    (Measure.pi fun l => P (J ω l))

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

def RepeatSamplingMoments {N : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ)
    (A : Ω → Finset (Fin N)) (m : ℕ) : Prop :=
  (∀ ω, (A ω).card = m) ∧ ∀ x : Fin N → ℝ,
    let μ := expectation (uniformVec _) x
    let Y := fun ω => ∑ i : ↥(A ω), 1 / (m : ℝ) * x i
    expectation p Y = μ ∧
    expectation p (fun ω => (Y ω - μ) ^ 2) =
      (N - m : ℝ) / (m * (N - 1 : ℝ)) *
        (expectation (uniformVec _) (fun i => x i ^ 2) - μ ^ 2)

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

def residualGram {Ω : Type u} {ι : Type v} [Fintype Ω] (p : Ω → ℝ) (r : Ω → ι → ℝ) :
    Matrix ι ι ℝ :=
  ∑ ω, p ω • vecMulVec (r ω) (r ω)

def outcomeResidual {Ω : Type u} {ι : Type v} {S : Ω → Type w} [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (w : (ω : Ω) → S ω → ℝ) (ω : Ω) (i : ι) : ℝ :=
  (∑ l, if J ω l = i then w ω l else 0) - b ω i

def outcomeLoad {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [DecidableEq ι]
    [∀ ω, Fintype (S ω)] (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι)
    (w : (ω : Ω) → S ω → ℝ) (i : ι) : ℝ :=
  expectation p fun ω => ∑ l, if J ω l = i then w ω l ^ 2 else 0

def IsWeightCertificate {Ω : Type u} {ι : Type v} [Fintype Ω] [DecidableEq ι]
    (p : Ω → ℝ) (r : Ω → ι → ℝ) (n l : ι → ℝ) : Prop :=
  n ≤ l ∧ (diagonal l - residualGram p r).PosSemidef

def IsOptimalWeightCertificate {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (D : Set (ι → ℝ)) (p : Ω → ℝ) (r : Ω → ι → ℝ) (n l d : ι → ℝ) : Prop :=
  IsWeightCertificate p r n l ∧ d ∈ D ∧
    (∀ a ∈ D, l ⬝ᵥ a ≤ l ⬝ᵥ d) ∧
    ∀ k, IsWeightCertificate p r n k → l ⬝ᵥ d ≤ k ⬝ᵥ d

/-! ## Principal theorems -/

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
          1.069 * threePairsError Q y < threePairsError (weighting w) x) := by
  sorry

/-- Real comparison for exact readings (Theorem 1(a)). -/
theorem weighting_within_half_pi :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p → Convex ℝ D → IsCompact D →
        (squaresIn D).Nonempty → ∃ w : (ω : Ω) → A ω → ℝ, ∀ Q : Method fun ω => ↥(A ω),
          ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
            samplingError p A b (weighting w) y ≤ π / 2 * samplingError p A b Q x := by
  sorry

/-- Real comparison for independent outcomes with dominated second moments (Theorem 1(b)). -/
theorem weighting_within_half_pi_outcomes :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)]
      (p : Ω → ℝ) (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)), IsProbVec p →
        Convex ℝ D → IsCompact D → (squaresIn D).Nonempty → ∃ w : (ω : Ω) → S ω → ℝ,
          ∀ Q : Method S, ∃ P ∈ twoPointOutcomeLaws D,
            ∀ P' ∈ outcomeLawsBelow D,
              outcomeError p J b (weighting w) P' ≤ π / 2 * outcomeError p J b Q P := by
  sorry

/-- Residual lower bound (Theorem 7, Appendix A). -/
theorem weighting_floor :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] (p : Ω → ℝ) (A : Ω → Finset ι)
      (b : Ω → ι → ℝ), IsProbVec p → ∀ M : Matrix ι ι ℝ, M.PosSemidef →
        ∀ Q : Method fun ω => ↥(A ω), ∃ x : ι → ℝ, (∀ i, x i ^ 2 = M i i) ∧
          2 / π * expectation p (fun ω => linearResidual M (A ω) (b ω)) ≤
            samplingError p A b Q x := by
  sorry

/-- Uniform weights matching linear prediction (Theorem 8, Appendix A). -/
theorem exists_weights_le_linear_residual :
    ∀ {Ω : Type u} {κ : Type v} [Fintype Ω] [Fintype κ] {p : Ω → ℝ}, (∀ ω, 0 ≤ p ω) →
      ∀ {S : Set (Matrix κ κ ℝ)}, S.Nonempty → Convex ℝ S → IsCompact S →
        (∀ M ∈ S, M.PosSemidef) → ∀ (A : Ω → Finset κ) (b : Ω → κ → ℝ),
          ∃ W, ∃ M₀ ∈ S, ∀ M ∈ S, weightingForm p A b W M ≤
            expectation p fun ω => linearResidual M₀ (A ω) (b ω) := by
  sorry

/-- Sharpness for the ordinary mean (Theorem 2(a)). -/
theorem weighting_half_pi_is_sharp :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι) (p : Ω → ℝ) (A : Ω → Finset ι)
      (Q : Method fun ω => ↥(A ω)), IsProbVec p ∧ ∀ w : (ω : Ω) → A ω → ℝ,
        ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
          c * samplingError p A (fun _ => uniformVec ι) Q y <
            samplingError p A (fun _ => uniformVec ι) (weighting w) x := by
  sorry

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
  sorry

/-- Affine sharpness for exact readings (Theorem 2 & Appendix D.1). -/
theorem affine_weighting_half_pi_is_sharp :
    ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
      (p : Ω → ℝ) (A : Ω → Finset ι) (Q : VectorMethod (fun ω => ↥(A ω)) Unit),
      IsProbVec p ∧ ∀ (a : Ω → Unit → ℝ) (W : (ω : Ω) → Matrix Unit (A ω) ℝ),
        ∃ x : ι → ℝ, (∀ i, |x i| ≤ 1) ∧ ∀ y : ι → ℝ, (∀ i, |y i| ≤ 1) →
          c * vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1) Q y <
            vectorSamplingError p A (fun _ => unitMeanTarget ι) (fun _ => 1)
              (affineWeighting a W) x := by
  sorry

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
              (fun ω y => a ω + weighting w ω y) (fun i => Measure.dirac (x i)) := by
  sorry

/-- Finite clipped comparison at `r = 3249, m = 13` (Appendix C). -/
theorem clipped_comparison_3249 :
    LevelOneHalfCap 3249 →
      ClippedComparison (seenHalf (r := 3249) (m := 13)) (halfMethod (12 / 25)) 1.0021 := by
  sorry

/-- Finite clipped comparison at `r = 2500, m = 10` (Section 4 & Appendix C). -/
theorem clipped_comparison_2500 :
    LevelOneHalfCap 2500 → HalfSampleExcess 10 (237 / 500) (4 / 10 ^ 6) →
      ClippedComparison (seenHalf (r := 2500) (m := 10)) (halfMethod (237 / 500)) 1.001 := by
  sorry

/-- Several targets from exact scalar readings (Theorem 4). -/
theorem vector_weighting_within_half_pi :
    ∀ {Ω : Type u} {ι : Type v} {κ : Type z} [Fintype Ω] [Fintype ι] [Fintype κ]
      (p : Ω → ℝ) (A : Ω → Finset ι) (B : Ω → Matrix κ ι ℝ) (L : Ω → Matrix κ κ ℝ)
      (D : Set (ι → ℝ)), IsProbVec p → (∀ ω, (L ω).PosSemidef) →
      Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ W : (ω : Ω) → Matrix κ (A ω) ℝ, ∀ Q : VectorMethod (fun ω => ↥(A ω)) κ,
        ∃ x ∈ squaresIn D, ∀ y ∈ squaresIn D,
          vectorSamplingError p A B L (vectorWeighting W) y ≤
            π / 2 * vectorSamplingError p A B L Q x := by
  sorry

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
            π / 2 * vectorOutcomeError p J B L Q P := by
  sorry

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
              π / 2 * vectorSamplingError p A B L Q x := by
  sorry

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
            π / 2 * shiftedVectorOutcomeError p J B L x₀ Q P := by
  sorry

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
                hermitianSamplingError p J B L (complexVectorWeighting W) x ≤ 4 / π * R := by
  sorry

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
                hermitianOutcomeError p J B L (complexVectorWeighting W) P ≤ 4 / π * R := by
  sorry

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
          L ≤ complexMeanError (uniformVec Ω) A (complexWeighting w) (fun i => (x i : ℂ)) := by
  sorry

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
            max c 0 * B < fourierRisk p (complexWeighting w) x := by
  sorry

/-- One system of weights in every dimension for exact readings (Theorem 6). -/
theorem euclidean_simultaneous_comparison :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
      (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ w : (ω : Ω) → ↥(A ω) → ℝ, ∀ k : ℕ, 0 < k →
        ∀ (Q : EuclideanMethod k fun ω => ↥(A ω)) (R : ℝ),
          (∀ x ∈ euclideanFeasible k D, euclideanError k p A b Q x ≤ R) →
          ∀ x ∈ euclideanFeasible k D,
            efficiency k * euclideanError k p A b (euclideanWeighting k w) x ≤ R := by
  sorry

/-- One system of weights in every dimension for independent outcomes (Theorem 6). -/
theorem euclidean_simultaneous_outcome_comparison :
    ∀ {Ω : Type u} {ι : Type v} {S : Ω → Type w}
      [Fintype Ω] [Fintype ι] [∀ ω, Fintype (S ω)] (p : Ω → ℝ)
      (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ) (D : Set (ι → ℝ)),
      IsProbVec p → Convex ℝ D → IsCompact D → (squaresIn D).Nonempty →
      ∃ w : (ω : Ω) → S ω → ℝ, ∀ k : ℕ, 0 < k → ∀ (Q : EuclideanMethod k S) (R : ℝ),
        (∀ P ∈ finiteSphereLaws k D, euclideanOutcomeError k p J b Q P ≤ R) →
        ∀ P ∈ euclideanOutcomeLaws k D,
          efficiency k * euclideanOutcomeError k p J b (euclideanWeighting k w) P ≤ R := by
  sorry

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
                  euclideanError k p (A n) b (affineEstimate k z W) (fun u => a u • e) := by
  sorry

/-- Simultaneous Euclidean sharpness for independent outcomes (Theorem 6 & Appendix D.4). -/
theorem euclidean_sharp_moments :
    ∃ (Ω ι : ℕ → Type) (_ : ∀ n, Fintype (Ω n)) (_ : ∀ n, Fintype (ι n))
      (A : ∀ n, Ω n → Finset (ι n)),
      ∀ k : ℕ, 0 < k → ∀ c : ℝ, c < 1 / efficiency k →
        ∀ᶠ n : ℕ in atTop, EuclideanMomentGap k (A n) c := by
  sorry

/-- Classical low-dimensional Gaussian efficiencies (Section 7.3). -/
theorem euclidean_efficiency_low_dims : efficiency 1 = 2 / π ∧ efficiency 2 = π / 4 := by
  sorry

/-- Dimension bounds and asymptotic limit of the Euclidean factor (Section 7.3 & Appendix D.4). -/
theorem euclidean_inverse_efficiency_tendsto_one :
    (∀ k : ℕ, 0 < k → 1 ≤ 1 / efficiency k ∧ 1 / efficiency k ≤ 1 + 1 / (k : ℝ)) ∧
    Tendsto (fun k => 1 / efficiency k) atTop (𝓝 1) := by
  sorry

/-- Simple random sampling minimax risks (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_srs :
    ∀ {N m k : ℕ}, 1 < N → 0 < m → ∀ hm : m ≤ N, 0 < k →
      let A := fun ω : Equiv.Perm (Fin N) =>
        (Finset.univ.map (Fin.castLEEmb hm)).map ω.symm.toEmbedding
      RepeatSamplingMoments (uniformVec _) A m ∧ RepeatPopulationRates (uniformVec _) A m k := by
  sorry

/-- Balanced fixed-size sampling minimax risks (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_balanced :
    ∀ {N m k : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
      1 < N → 0 < m → m ≤ N → 0 < k → IsProbVec p → RepeatSamplingMoments p A m →
        RepeatPopulationRates p A m k := by
  sorry

/-- Expected-site minimax lower bound for exact readings (Theorem 13, Appendix E). -/
theorem weighting_repeat_lower_expected_exact :
    ∀ {N m : ℕ} {Ω : Type u} [Fintype Ω] (p : Ω → ℝ) (A : Ω → Finset (Fin N)),
      1 < N → 0 < m → m ≤ N → IsProbVec p → expectation p (fun ω => ((A ω).card : ℝ)) ≤ m →
        let v := Real.sqrt ((N - m : ℝ) / (m * (N - 1 : ℝ)))
        ∀ Q : Method fun ω => ↥(A ω), ∃ x : Fin N → ℝ, (∀ i, |x i| = 1) ∧
          (v / (1 + v)) ^ 2 ≤ samplingError p A (fun _ => uniformVec (Fin N)) Q x := by
  sorry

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
          (σ / (1 + σ)) ^ 2 ≤ outcomeError p J (fun _ => uniformVec (Fin N)) Q P := by
  sorry

/-- Characterization of diagonal certificates (Section 6, eq. (3)). -/
theorem is_weight_certificate_iff :
    ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι] [DecidableEq ι]
      {p : Ω → ℝ} {r : Ω → ι → ℝ} {n l : ι → ℝ}, IsProbVec p →
      (IsWeightCertificate p r n l ↔
        n ≤ l ∧ ∀ x : ι → ℝ, (expectation p fun ω => (r ω ⬝ᵥ x) ^ 2) ≤ ∑ i, l i * (x i) ^ 2) := by
  sorry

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
          samplingError p A b (weighting fun ω j => W ω j) x ≤ l ⬝ᵥ M.diag := by
  sorry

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
          ∀ a ∈ D, (∀ i, ∫ t, t ^ 2 ∂P i ≤ a i) → outcomeError p J b (weighting w) P ≤ l ⬝ᵥ d := by
  sorry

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
        ∀ W' k, IsWeightCertificate p (r W') 0 k → l ⬝ᵥ M.diag ≤ k ⬝ᵥ M.diag := by
  sorry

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
        ∀ w' k, IsWeightCertificate p (r w') (n w') k → l ⬝ᵥ d ≤ k ⬝ᵥ d := by
  sorry

end WeightedMeans.Main
