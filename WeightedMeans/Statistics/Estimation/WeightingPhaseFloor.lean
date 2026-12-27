module

public import WeightedMeans.Statistics.Estimation.WeightingPhaseLaws
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Tactic

@[expose] public section

/-! # The risk forced by finite complex observations

For each even phase count an arbitrary prediction function is applied only
to finitely many possible vectors. Its risk, averaged over latent Gaussian
populations, is bounded below by the sum of two real regression residuals.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation

open Matrix MeasureTheory ProbabilityTheory Real Finset
open WeightedMeans.Foundations.Probability WeightedMeans.Foundations.Decision

namespace ComplexDesign

variable {ι Λ S Ω : Type*} {D : Set (ι → ℝ)} {fixed : Prop} {m : Moments ι} {n : ℕ}

/-- Every estimator sees only finitely many possible tuples of vertices. -/
theorem vertex_method [Fintype S] [MeasurableSpace Ω] (n : ℕ) (s : S → ℝ)
    (Q : (S → ℂ) → ℝ) {X : Ω → S → Bool → ℝ} (hX : Measurable X) :
    Measurable (fun z => Q fun l => vertex n (s l) (X z l)) ∧
      ∃ B, ∀ z, ‖Q fun l => vertex n (s l) (X z l)‖ ≤ B := by
  let φ (z : Ω) (l : S) := vertex n (s l) (X z l)
  have meas : Measurable φ := .of_eval fun l =>
    (measurable_vertex _ _).comp ((measurable_pi_apply l).comp hX)
  have fin : (Set.range φ).Finite := by
    refine (Set.Finite.pi' fun l : S => finite_vertex n (s l)).subset ?_
    rintro _ ⟨z, rfl⟩ l
    exact ⟨_, rfl⟩
  have := fin.fintype
  let q : Set.range φ → ℝ := fun v => Q v.1
  obtain ⟨B, hB⟩ := (Set.finite_range fun v => ‖q v‖).bddAbove
  have ψ : Measurable (fun z => (⟨φ z, z, rfl⟩ : Set.range φ)) := meas.subtype_mk
  exact ⟨(measurable_of_finite q).comp ψ,
    B, fun z => hB ⟨⟨_, z, rfl⟩, rfl⟩⟩

variable [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

omit [DecidableEq Λ] in
private theorem target_moment (hm : m ∈ momentSet D fixed) (hn : 1 < n) (J : Λ → ι)
    (b : ι → ℂ) (d : Bool) (j : ι × Bool) :
    ∫ z, complexPart (∑ i, b i * means (phaseLaw n m z.1) i) d * z.1 j
      ∂hidden m (liftIndices J) = polygonFactor n * ∑ i, m.1 j i * row b d i := by
  have n0 : 0 < n := by omega
  have int (k : ι × Bool) : Integrable (fun g : EuclideanSpace ℝ (ι × Bool) =>
      row b d k * (coordinates (means (phaseLaw n m g)) k * g j)) (multivariateGaussian 0 m.1) :=
    ((memLp_mean_phaseLaw n0 k.1 k.2).integrable_mul
      ((hasGaussianLaw_coordinates m.1).eval j).memLp_two).const_mul _
  unfold hidden
  rw [integral_fun_fst fun g : EuclideanSpace ℝ (ι × Bool) =>
    complexPart (∑ i, b i * means (phaseLaw n m g) i) d * g j]
  simp only [← sum_row, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => int i]
  simp only [integral_const_mul, coordinates, integral_mean_phaseLaw_mul hm hn, probReal_univ,
    one_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hm.1.1.isHermitian.apply i j]
  simp only [star_trivial]
  ring

set_option maxHeartbeats 600000 in
/-- One draw and one arbitrary estimator. The latent population is shared
between the target and the observations. -/
theorem draw_floor (hm : m ∈ momentSet D fixed) (hn : 1 < n) (J : Λ → ι)
    [Fintype S] {e : S → Λ} (he : Function.Injective e)
    {A : Finset ((ι × Bool) ⊕ (Λ × Bool))} (mem : ∀ l d, .inr (e l, d) ∈ A)
    (b : ι → ℂ) (Q : (S → ℂ) → ℂ) :
    Integrable (fun g : EuclideanSpace ℝ (ι × Bool) =>
      ∫ y, ‖Q y - ∑ i, b i * means (phaseLaw n m g) i‖ ^ 2
        ∂Measure.pi fun l => phaseLaw n m g (J (e l))) (multivariateGaussian 0 m.1) ∧
    polygonFactor n ^ 2 * (∑ d, linearResidual (noisyCovariance (liftIndices J) m) A
      (Sum.elim (row b d) 0)) ≤
        ∫ g : EuclideanSpace ℝ (ι × Bool), ∫ y, ‖Q y - ∑ i, b i * means (phaseLaw n m g) i‖ ^ 2
          ∂Measure.pi (fun l => phaseLaw n m g (J (e l))) ∂multivariateGaussian 0 m.1 := by
  let T (g : EuclideanSpace ℝ (ι × Bool)) := ∑ i, b i * means (phaseLaw n m g) i
  let L := liftIndices J
  let U := EuclideanSpace ℝ (ι × Bool) × (Λ × Bool → ℝ)
  let s (l : S) := m.2 (J (e l), false)
  let q (y : A → ℝ) := Q fun l => vertex n (s l) (fun d => y ⟨.inr (e l, d), mem l d⟩)
  let Y (z : U) := q fun k => copies L k z
  have ht (d : Bool) : MemLp (fun g => complexPart (T g) d) 2 (multivariateGaussian 0 m.1) := by
    unfold T
    simp_rw [← sum_row]
    exact memLp_finsetSum _ fun k _ =>
      (memLp_mean_phaseLaw (by omega : 0 < n) k.1 k.2).const_mul (row b d k)
  have pq (d : Bool) : Measurable (fun y => complexPart (q y) d) ∧
      ∃ B, ∀ y, ‖complexPart (q y) d‖ ≤ B :=
    vertex_method n s (fun y => complexPart (Q y) d)
      (X := fun (y : A → ℝ) l t => y ⟨.inr (e l, t), mem l t⟩)
      (.of_eval fun _ => .of_eval fun _ => measurable_pi_apply _)
  have pred : AEMeasurable (fun (z : U) (k : A) => copies L k z) (hidden m L) :=
    .of_eval fun k => ((hasGaussianLaw_copies L).eval k).aemeasurable
  have hq (d : Bool) : MemLp (fun z => complexPart (Y z) d) 2 (hidden m L) := by
    obtain ⟨meas, B, hB⟩ := pq d
    exact .of_bound (meas.comp_aemeasurable pred).aestronglyMeasurable B
      (.of_forall fun z => hB (fun k => copies L k z))
  let E (d : Bool) (z : U) := (complexPart (Y z) d - complexPart (T z.1) d) ^ 2
  have part (d : Bool) : Integrable (E d) (hidden m L) :=
    ((hq d).sub ((ht d).comp_fst _)).integrable_sq
  have lower (d : Bool) : polygonFactor n ^ 2 * linearResidual (noisyCovariance L m) A
      (Sum.elim (row b d) 0) ≤ ∫ z, E d z ∂hidden m L :=
    sq_mul_linearResidual_noisy_le hm.1 L A (row b d) (pq d).1 (hq d) (ht d)
      (target_moment hm hn J b d)
  have int : Integrable (fun z : U => ‖Y z - T z.1‖ ^ 2) (hidden m L) := by
    simp_rw [norm_sub_sq_eq]
    exact integrable_finsetSum _ fun d _ => part d
  have floor : polygonFactor n ^ 2 * (∑ d, linearResidual (noisyCovariance L m) A
      (Sum.elim (row b d) 0)) ≤ ∫ z, ‖Y z - T z.1‖ ^ 2 ∂hidden m L := by
    simp_rw [norm_sub_sq_eq]
    rw [integral_finsetSum _ fun d _ => part d, Finset.mul_sum]
    exact sum_le_sum fun d _ => lower d
  have given (g : EuclideanSpace ℝ (ι × Bool)) :
      ∫ y, ‖Y (g, y) - T g‖ ^ 2 ∂Measure.pi (fun l => noise m (L l)) =
        ∫ y, ‖Q y - ∑ i, b i * means (phaseLaw n m g) i‖ ^ 2
          ∂Measure.pi fun l => phaseLaw n m g (J (e l)) :=
    integral_phaseDraw_pi (m := m) (n := n) J g he fun y => ‖Q y - T g‖ ^ 2
  unfold hidden at int floor
  rw [integral_prod _ int] at floor
  have left := int.integral_prod_left
  simp only [given] at floor left
  exact ⟨left, floor⟩

end ComplexDesign

end WeightedMeans.Statistics.Estimation
