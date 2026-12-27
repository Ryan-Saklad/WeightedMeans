module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanOutcomesStatement

@[expose] public section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open MeasureTheory

universe u v w

/-- Integrability of the actual squared loss for every draw, with
independent slots even when multiple slots name the same unit. -/
def IntegrableOutcomeLoss (k : ℕ) {Ω : Type u} {ι : Type v} {S : Ω → Type w}
    [Fintype ι] [∀ ω, Fintype (S ω)] (J : (ω : Ω) → S ω → ι) (b : Ω → ι → ℝ)
    (Q : Method k S) (P : ι → Measure (Score k)) : Prop :=
  ∀ ω, Integrable (fun y => ‖Q ω y - ∑ i, b ω i • means k P i‖ ^ 2)
    (Measure.pi fun l => P (J ω l))

/-- The exact risk decomposition uses joint squared lengths. It does
not require independence between coordinates of the same score. -/
def IndependentScoreRisk : Prop :=
  ∀ {k : ℕ} {S : Type u} [Fintype S] {P : S → Measure (Score k)} [∀ l, IsProbabilityMeasure (P l)],
    (∀ l, MemLp (fun t => t) 2 (P l)) → ∀ (w : S → ℝ) (c : Score k),
    Integrable (fun y => ‖∑ l, w l • y l - c‖ ^ 2) (Measure.pi P) ∧
    (∫ y, ‖∑ l, w l • y l - c‖ ^ 2 ∂Measure.pi P) = ‖∑ l, w l • means k P l - c‖ ^ 2 +
      ∑ l, w l ^ 2 * ((∫ t, ‖t‖ ^ 2 ∂P l) - ‖means k P l‖ ^ 2)

end WeightedMeans.Statistics.Estimation.EuclideanMean
