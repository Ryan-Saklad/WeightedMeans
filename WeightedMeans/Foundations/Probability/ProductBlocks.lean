module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

@[expose] public section

/-! # Grouping independent coordinates of a finite product

Flattening a finite product of finite product laws preserves the product law.
Consequently arbitrary measurable transformations applied to disjoint blocks
are independent, including when several blocks have the same marginal law.
-/

noncomputable section

namespace WeightedMeans.Foundations.Probability

open MeasureTheory ProbabilityTheory Finset

variable {I J K X Y : Type*} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace X]
  [MeasurableSpace Y]

/-- Independent point masses form a point mass on the whole vector. -/
theorem pi_dirac_eq {V : I → Type*} [∀ i, MeasurableSpace (V i)] (x : ∀ i, V i) :
    (Measure.pi fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  simp only [Measure.dirac_apply' _ (hs _), Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, x i ∈ s i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.2 h)]
    exact (prod_eq_one fun i _ => Set.indicator_of_mem (h i) _).symm
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [Set.indicator_of_notMem fun all => h (Set.mem_univ_pi.1 all)]
    exact (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- Grouping a finite product into rows does not change its distribution. -/
theorem map_uncurry_pi (μ : I × J → Measure X) [∀ k, SigmaFinite (μ k)] :
    (Measure.pi fun i => Measure.pi fun j => μ (i, j)).map
      (fun x k => x k.1 k.2) = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have h : Measurable (fun (x : I → J → X) (k : I × J) => x k.1 k.2) :=
    .of_eval fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have pre : (fun (x : I → J → X) (k : I × J) => x k.1 k.2) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i => Set.pi Set.univ fun j => s (i, j) := by
    ext x
    simp [Set.mem_pi, Prod.forall]
  rw [Measure.map_apply h (MeasurableSet.univ_pi hs), pre, Measure.pi_pi,
    Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => Measure.pi_pi _ _

/-- Measurable transformations of distinct rows have the product of the
transformed row laws. -/
theorem map_pi_blocks (μ : I × J → Measure X) [∀ k, IsProbabilityMeasure (μ k)]
    {e : K → I} (he : Function.Injective e) {F : K → (J → X) → Y}
    (hf : ∀ k, Measurable (F k)) :
    (Measure.pi μ).map (fun x k => F k (fun j => x (e k, j))) =
      Measure.pi fun k => (Measure.pi fun j => μ (e k, j)).map (F k) := by
  let P (i : I) := Measure.pi fun j => μ (i, j)
  have ind : iIndepFun (fun (i : I) (x : I → J → X) => x i) (Measure.pi P) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have h : Measurable (fun (x : I → J → X) (k : I × J) => x k.1 k.2) :=
    .of_eval fun k => (measurable_pi_apply k.2).comp (measurable_pi_apply k.1)
  have f : Measurable (fun (x : I × J → X) k => F k (fun j => x (e k, j))) :=
    .of_eval fun k => (hf k).comp (.of_eval fun j => measurable_pi_apply _)
  rw [← map_uncurry_pi μ, Measure.map_map f h]
  have joint : iIndepFun (fun k (x : I → J → X) => F k (x (e k))) (Measure.pi P) :=
    (ind.precomp he).comp F hf
  change (Measure.pi P).map (fun x k => F k (x (e k))) = _
  refine (joint.map_fun_eq_pi_map fun k =>
    ((hf k).comp (measurable_pi_apply (e k))).aemeasurable).trans ?_
  congr 1
  funext k
  have eq := Measure.map_map (μ := Measure.pi P) (hf k) (measurable_pi_apply (e k))
  have ev : (Measure.pi P).map (fun x => x (e k)) = P (e k) :=
    (measurePreserving_eval P (e k)).map_eq
  rw [ev] at eq
  exact eq.symm

end WeightedMeans.Foundations.Probability
