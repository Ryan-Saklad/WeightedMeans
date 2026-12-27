module

public import WeightedMeans.Statistics.Estimation.WeightingAffineSharpStatement
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-! # Observing blocks with independent outcomes

Replace every population unit by a block of `N` distinct units. Their
laws may differ. One draw reveals all the blocks indexed by that draw.
A method on the original population is applied to the empirical block
means. Its target now depends on the averages of the individual means.
-/

namespace WeightedMeans.Statistics.Estimation

open MeasureTheory Real WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped NNReal

universe u v w

noncomputable section

/-- Each selected unit contributes a block of `N` units. -/
def blockDraw {ι : Type v} (N : ℕ) (s : Finset ι) : Finset (ι × Fin N) :=
  s ×ˢ Finset.univ

/-- The `j`th unit of a selected block. -/
def blockSlot {ι : Type v} {s : Finset ι} {N : ℕ} (i : s) (j : Fin N) : blockDraw N s :=
  ⟨(i, j), Finset.mem_product.mpr ⟨i.property, Finset.mem_univ j⟩⟩

/-- Distribute the target coefficient equally among the units of its block. -/
def blockTarget {Ω : Type u} {ι : Type v} (N : ℕ) (b : Ω → ι → ℝ)
    (ω : Ω) (z : ι × Fin N) : ℝ :=
  b ω z.1 * uniformVec (Fin N) z.2

/-- Population means of the individual blocks. -/
def blockMeans {ι : Type v} {N : ℕ} (P : ι × Fin N → Measure ℝ) (i : ι) : ℝ :=
  expectation (uniformVec (Fin N)) fun j => ∫ t, t ∂P (i, j)

/-- Use repetition `r` from each unit, averaging within each selected block. -/
def blockEstimate {Ω : Type u} {ι : Type v} (A : Ω → Finset ι) (N : ℕ) {k : ℕ} (r : Fin k)
    (Q : Method fun ω => ↥(A ω)) : Method fun ω => ↥(blockDraw N (A ω)) × Fin k :=
  fun ω y => Q ω (fun i => expectation (uniformVec (Fin N)) fun j => y (blockSlot i j, r))

/-- The squared loss is integrable on the independent observations for every draw. -/
def IntegrableOutcomeLoss {Ω : Type u} {ι : Type v} {S : Ω → Type w} [Fintype ι]
    [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : Method S) (P : ι → Measure ℝ) : Prop :=
  ∀ ω, Integrable (fun y => (Q ω y - ∑ i, b ω i * ∫ t, t ∂P i) ^ 2)
    (Measure.pi fun j => P (J ω j))

/-- With unit second-moment bounds the block means lie in the unit cube.
For a method with sup-norm Lipschitz constant `L`, the additive error term
is at most `(1 + 1/a) L²` times the mean number of selected blocks over `N`. -/
def BlockAverageRiskBound : Prop :=
  ∀ {Ω : Type u} {ι : Type v} [Fintype Ω] [Fintype ι]
    (p : Ω → ℝ) (A : Ω → Finset ι) (b : Ω → ι → ℝ)
    (Q : Method fun ω => ↥(A ω)) (L : ℝ≥0), IsProbVec p →
    (∀ ω, LipschitzWith L (Q ω)) → ∀ (N k : ℕ) (r : Fin k), 0 < N →
    ∀ a : ℝ, 0 < a → ∀ P : ι × Fin N → Measure ℝ, P ∈ outcomeLawsBelow {fun _ => 1} →
    (∀ i, |blockMeans P i| ≤ 1) ∧
    IntegrableOutcomeLoss (fun _ j => (j.1 : ι × Fin N)) (blockTarget N b) (blockEstimate A N r Q) P ∧
    outcomeError p (fun _ j => (j.1 : ι × Fin N)) (blockTarget N b) (blockEstimate A N r Q) P ≤
      (1 + a) * samplingError p A b Q (blockMeans P) +
        (1 + a⁻¹) * (L : ℝ) ^ 2 * (expectation p fun ω => ((A ω).card : ℝ)) / N

/-- The factor cannot be lowered even against affine rules, with all
independent laws of second moment at most one on the competing side.
The design is common to every positive repetition count. The winning rule
is continuous and has integrable squared loss for all admissible laws. -/
def AffineWeightingHalfPiIsSharpMoments : Prop :=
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
            (fun ω y => a ω + weighting w ω y) (fun i => Measure.dirac (x i))

/-- One-coordinate vector form of the second-moment lower bound.
The competing method's continuous coordinate has integrable squared loss. -/
def AffineVectorWeightingHalfPiIsSharpMoments : Prop :=
  ∀ c < π / 2, ∃ (Ω ι : Type) (_ : Fintype Ω) (_ : Fintype ι)
    (p : Ω → ℝ) (A : Ω → Finset ι), IsProbVec p ∧
    ∀ k : ℕ, 0 < k → ∃ Q : VectorMethod (fun ω => ↥(A ω) × Fin k) Unit,
      (∀ ω, Continuous (Q ω)) ∧
      (∀ P ∈ outcomeLawsBelow {fun _ : ι => 1}, IntegrableOutcomeLoss
        (fun _ j => (j.1 : ι)) (fun _ => uniformVec ι) (fun ω y => Q ω y ()) P) ∧
      ∀ (a : Ω → Unit → ℝ) (W : (ω : Ω) → Matrix Unit (↥(A ω) × Fin k) ℝ),
        ∃ x : ι → ℝ, (∀ i, |x i| = 1) ∧ ∀ P ∈ outcomeLawsBelow {fun _ : ι => 1},
          c * vectorOutcomeError p (fun _ j => (j.1 : ι)) (fun _ => unitMeanTarget ι)
            (fun _ => 1) Q P <
          vectorOutcomeError p (fun _ j => (j.1 : ι)) (fun _ => unitMeanTarget ι)
            (fun _ => 1) (affineWeighting a W) (fun i => Measure.dirac (x i))

end

end WeightedMeans.Statistics.Estimation
