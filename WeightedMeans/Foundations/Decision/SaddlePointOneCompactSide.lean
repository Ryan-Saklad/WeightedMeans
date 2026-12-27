module

public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Sion

@[expose] public section

/-! # Saddle points when only one side is compact

Sion's theorem gives a saddle point of `f` on `X × Y` if both sets are convex and compact. The set
`X` of strategies need not be compact. It is enough that very large strategies are of no use. This
is so if the worst case of a strategy grows with its norm
(`exists_isSaddlePointOn_of_isBounded`). It is also enough that a strategy with a small worst case
can be replaced by one of bounded norm that is nowhere worse (`exists_isSaddlePointOn_of_replace`).
This form also covers strategies with coordinates that do not matter.
-/

namespace WeightedMeans.Foundations.Decision

open Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {X : Set E} {Y : Set F} {f : E → F → ℝ}

/-- **A saddle point with one compact side.** Let `X` be convex and closed and `Y` convex and
compact. Let `f x y` be convex in `x` and quasiconcave in `y`, with the usual continuity. Suppose
for every bound `c` there is a radius `R`: every `x` with `f x y ≤ c` for all `y` can be replaced by
some `x'` of norm at most `R` with `f x' y ≤ f x y` for all `y`. Then `f` has a saddle point. -/
theorem exists_isSaddlePointOn_of_replace (ne_X : X.Nonempty) (cX : Convex ℝ X)
    (closed_X : IsClosed X) (ne_Y : Y.Nonempty) (cY : Convex ℝ Y) (kY : IsCompact Y)
    (hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hfy' : ∀ y ∈ Y, ConvexOn ℝ X fun x => f x y)
    (hfx : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y) (hfx' : ∀ x ∈ X, QuasiconcaveOn ℝ Y (f x))
    (replace : ∀ c, ∃ R, ∀ x ∈ X, (∀ y ∈ Y, f x y ≤ c) →
      ∃ x' ∈ X, ‖x'‖ ≤ R ∧ ∀ y ∈ Y, f x' y ≤ f x y) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b := by
  obtain ⟨x₀, hx₀⟩ := ne_X
  obtain ⟨m, -, hm⟩ := (hfx x₀ hx₀).exists_isMaxOn ne_Y kY
  obtain ⟨R, hR⟩ := replace (f x₀ m)
  let r := max R ‖x₀‖ + 1
  let B := X ∩ closedBall 0 r
  have cB : Convex ℝ B := cX.inter (convex_closedBall 0 r)
  have mem_B {x : E} (hx : x ∈ X) (hn : ‖x‖ ≤ r) : x ∈ B := ⟨hx, mem_closedBall_zero_iff.2 hn⟩
  have x₀B : x₀ ∈ B := mem_B hx₀ ((le_max_right R _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨a, ha, b, hb, hs⟩ := Sion.exists_isSaddlePointOn (X := B) (Y := Y) (f := f) ⟨x₀, x₀B⟩ cB
    ((isCompact_closedBall 0 r).inter_left closed_X)
    (fun y hy => (hfy y hy).mono inter_subset_left)
    (fun y hy => ((hfy' y hy).subset inter_subset_left cB).quasiconvexOn) cY ne_Y kY
    (fun x hx => hfx x hx.1) (fun x hx => hfx' x hx.1)
  obtain ⟨a', ha', small, better⟩ := hR a ha.1 fun y hy => (hs x₀ x₀B y hy).trans (hm hb)
  have a'R : ‖a'‖ + 1 ≤ r := by
    have := le_max_left R ‖x₀‖
    simp only [r]
    linarith
  have near : IsLocalMinOn (fun x => f x b) X a' := by
    filter_upwards [inter_mem_nhdsWithin X (ball_mem_nhds a' one_pos)] with z hz
    refine (better b hb).trans (hs z (mem_B hz.1 ?_) b hb)
    have := norm_le_norm_add_norm_sub' z a'
    have := mem_ball_iff_norm.1 hz.2
    linarith
  have everywhere := IsMinOn.of_isLocalMinOn_of_convexOn ha' near (hfy' b hb)
  refine ⟨a', ha', b, hb, fun x hx y hy => ?_⟩
  calc f a' y ≤ f a y := better y hy
    _ ≤ f a' b := hs a' (mem_B ha' (by linarith)) y hy
    _ ≤ f x b := everywhere hx

/-- **A saddle point if the worst case grows.** Let `X` be convex and closed and `Y` convex and
compact. Let `f x y` be convex in `x` and quasiconcave in `y`, with the usual continuity. If for
every bound `c` the set of all `x` with `f x y ≤ c` for all `y` is bounded, then `f` has a saddle
point. -/
theorem exists_isSaddlePointOn_of_isBounded (ne_X : X.Nonempty) (cX : Convex ℝ X)
    (closed_X : IsClosed X) (ne_Y : Y.Nonempty) (cY : Convex ℝ Y) (kY : IsCompact Y)
    (hfy : ∀ y ∈ Y, LowerSemicontinuousOn (fun x => f x y) X)
    (hfy' : ∀ y ∈ Y, ConvexOn ℝ X fun x => f x y)
    (hfx : ∀ x ∈ X, UpperSemicontinuousOn (f x) Y) (hfx' : ∀ x ∈ X, QuasiconcaveOn ℝ Y (f x))
    (bounded : ∀ c, Bornology.IsBounded {x ∈ X | ∀ y ∈ Y, f x y ≤ c}) :
    ∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b := by
  refine exists_isSaddlePointOn_of_replace ne_X cX closed_X ne_Y cY kY hfy hfy' hfx hfx' fun c => ?_
  obtain ⟨R, hR⟩ := (bounded c).exists_norm_le
  exact ⟨R, fun x hx hc => ⟨x, hx, hR x ⟨hx, hc⟩, fun _ _ => le_rfl⟩⟩

end WeightedMeans.Foundations.Decision
