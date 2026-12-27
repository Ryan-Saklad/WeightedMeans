module

public import WeightedMeans.Statistics.Estimation.WeightingOutcomes
public import WeightedMeans.Statistics.Estimation.WeightingPhaseStatement
public import WeightedMeans.Statistics.Estimation.WeightingPolygon
import Mathlib.Tactic

@[expose] public section

/-! # Real covariance matrices for complex means

Each coordinate of the latent population has two real components. We require
equal marginal variances and zero covariance within each pair. These linear
constraints suffice for the phase argument. They allow all cross-coordinate
covariances compatible with positive semidefiniteness.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Real

namespace ComplexDesign

variable {ι : Type*}

variable {Λ : Type*}

/-- The two real observation slots for one complex coordinate. -/
def liftIndices (J : Λ → ι) (l : Λ × Bool) : ι × Bool := (J l.1, l.2)

/-- The common second moment of the two real coordinates after averaging
a population and its quarter turn. -/
def halfRadii (s : ι → ℝ) (k : ι × Bool) : ℝ := s k.1 / 2

abbrev Moments (ι : Type*) :=
  Matrix (ι × Bool) (ι × Bool) ℝ × (ι × Bool → ℝ)

/-- When `fixed` holds each observed copy has zero fresh variance. -/
def momentSet (D : Set (ι → ℝ)) (fixed : Prop) : Set (Moments ι) :=
  {m | m ∈ momentsIn (halfRadii '' D) ∧ (∀ i,
    m.1 (i, false) (i, false) = m.1 (i, true) (i, true)) ∧
    (∀ i, m.1 (i, false) (i, true) = 0) ∧ (∀ _ : fixed, ∀ k, m.1 k k = m.2 k)}

theorem halfRadii_linear : IsLinearMap ℝ (halfRadii (ι := ι)) where
  map_add x y := by ext; simp [halfRadii, add_div]
  map_smul a x := by ext; simp [halfRadii, mul_div_assoc]

variable {D : Set (ι → ℝ)} {fixed : Prop}

theorem convex_momentSet (cD : Convex ℝ D) : Convex ℝ (momentSet D fixed) := by
  rintro ⟨M, s⟩ ⟨hM, md, mz, mf⟩ ⟨N, t⟩ ⟨hN, nd, nz, nf⟩ a c ha hc h
  dsimp only at md mz mf nd nz nf
  refine ⟨convex_momentsIn (cD.is_linear_image halfRadii_linear) hM hN ha hc h, ?_, ?_, ?_⟩
  · intro i
    change a * M (i, false) (i, false) + c * N (i, false) (i, false) =
      a * M (i, true) (i, true) + c * N (i, true) (i, true)
    rw [md, nd]
  · intro i
    change a * M (i, false) (i, true) + c * N (i, false) (i, true) = 0
    rw [mz, nz, mul_zero, mul_zero, add_zero]
  · intro f i
    change a * M i i + c * N i i = a * s i + c * t i
    rw [mf f, nf f]

theorem compact_momentSet [Fintype ι] (kD : IsCompact D) :
    IsCompact (momentSet D fixed) := by
  have k : IsCompact (momentsIn (halfRadii '' D)) :=
    isCompact_momentsIn (kD.image (by unfold halfRadii; fun_prop))
  rw [momentSet, Set.ofPred_and]
  refine k.inter_right ?_
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)).inter
    ((isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)))

/-- Real and imaginary parts indexed by a pair. -/
def coordinates (x : ι → ℂ) (k : ι × Bool) : ℝ := complexPart (x k.1) k.2

/-- Rotating by a quarter turn preserves the squared modulus and interchanges
the two squared components. -/
def turn (x : ι → ℂ) (i : ι) : ℂ := Complex.I * x i

/-- Average the means with their quarter turn to obtain admissible moments. -/
def populationMoments (x : ι → ℂ) (s : ι → ℝ) : Moments ι :=
  ((1 / 2 : ℝ) • vecMulVec (coordinates x) (coordinates x) +
    (1 / 2 : ℝ) • vecMulVec (coordinates (turn x)) (coordinates (turn x)), halfRadii s)

theorem diagonal_populationMoments (x : ι → ℂ) (s : ι → ℝ) (k : ι × Bool) :
    (populationMoments x s).1 k k = ‖x k.1‖ ^ 2 / 2 := by
  rcases k with ⟨i, _ | _⟩ <;>
    simp [populationMoments, coordinates, complexPart, turn, vecMulVec_apply, Complex.sq_norm,
      Complex.normSq_apply] <;> ring

theorem populationMoments_mem {x : ι → ℂ} {s : ι → ℝ} (hs : s ∈ D)
    (le : ∀ i, ‖x i‖ ^ 2 ≤ s i) (eq : fixed → ∀ i, ‖x i‖ ^ 2 = s i) :
    populationMoments x s ∈ momentSet D fixed := by
  have pos (y : ι → ℂ) : (vecMulVec (coordinates y) (coordinates y)).PosSemidef :=
    by simpa using posSemidef_vecMulVec_self_star (coordinates y)
  have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨⟨((pos x).smul h).add ((pos (turn x)).smul h), ⟨s, hs, rfl⟩, fun k => ?_⟩,
    fun i => ?_, fun i => ?_, fun f k => ?_⟩
  · rw [diagonal_populationMoments]
    exact div_le_div_of_nonneg_right (le k.1) zero_le_two
  · rw [diagonal_populationMoments, diagonal_populationMoments]
  · simp [populationMoments, coordinates, complexPart, turn, vecMulVec_apply]
    ring
  · rw [diagonal_populationMoments, eq f]
    rfl

theorem momentSet_nonempty (ne : (complexSquaresIn D).Nonempty) :
    (momentSet D fixed).Nonempty := by
  obtain ⟨x, hx⟩ := ne
  exact ⟨_, populationMoments_mem (x := x) (s := fun i => ‖x i‖ ^ 2)
    hx (fun _ => le_rfl) fun _ _ => rfl⟩

variable {m : Moments ι}

theorem radius_nonneg (hm : m ∈ momentSet D fixed) (k : ι × Bool) : 0 ≤ m.2 k :=
  hm.1.1.diag_nonneg.trans (hm.1.2.2 k)

theorem radius_eq (hm : m ∈ momentSet D fixed) (i : ι) (d : Bool) :
    m.2 (i, d) = m.2 (i, false) := by
  obtain ⟨s, _, hs⟩ := hm.1.2.1
  rw [← hs]
  rfl

/-- One row of the real matrix representing a complex linear functional. -/
def row (b : ι → ℂ) (d : Bool) (k : ι × Bool) : ℝ :=
  if k.2 then complexPart (b k.1 * Complex.I) d else complexPart (b k.1) d

theorem sum_row [Fintype ι] (b x : ι → ℂ) (d : Bool) :
    ∑ k, row b d k * coordinates x k = complexPart (∑ i, b i * x i) d := by
  rw [Fintype.sum_prod_type]
  cases d <;> simp only [complexPart, Complex.re_sum, Complex.im_sum, Bool.false_eq_true,
    ↓reduceIte] <;>
    (refine Finset.sum_congr rfl fun i _ => ?_; simp [row, complexPart, coordinates])
  ring

end ComplexDesign

end WeightedMeans.Statistics.Estimation
