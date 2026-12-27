module

public import WeightedMeans.Foundations.Probability.UniformBridges
public import WeightedMeans.Foundations.Probability.Product
public import WeightedMeans.Foundations.Probability.Uniform
public import WeightedMeans.Foundations.Decision.UniformExpectation

/-! # Algebra of uniform laws

Facts about the uniform vector `uniformVec` and the uniform `PMF` `uniformPMF` on
finite types.

* Pushing forward. A map whose fibres all have the same positive size carries the
  uniform law to the uniform law (`pushMass_uniformVec_of_card_fiber`); in general
  the image mass of `b` is the fibre size over `|α|` (`pushMass_uniformVec_apply`).
  Instances: an equivalence (`pushMass_uniformVec_equiv`), `Bool.not`, the two
  projections of a product (`pushMass_fst_uniformVec`, `pushMass_snd_uniformVec`)
  and the restriction of a dependent function to the coordinates satisfying a
  predicate (`pushMass_restrict_uniformVec`).
* Products. The uniform law on `α × β` is the product of the uniform laws
  (`uniformVec_prod_apply`), and the uniform law on a finite product of types is
  the `tensor` of the coordinate uniform laws (`tensor_uniformVec`); iid fair coins
  are uniform on `ι → Bool` (`tensor_fairCoin`).
* Expectations. Uniform expectation is invariant under an equivalence
  (`expectation_uniformVec_comp_equiv`) and factors over a product
  (`expectation_uniformVec_prod`).
* Equal fibres for `uniformPMF`: a map whose fibres have one common size carries the
  uniform `PMF` to the uniform `PMF` (`uniformPMF_map_of_card_fiber`,
  `uniformPMF_map_of_fiber_card_eq`); a surjective additive homomorphism of finite groups
  does (`uniformPMF_map_of_surjective_addHom`). A set has uniform mass its size over
  `|α|` (`toMeasure_real_uniformPMF_apply`), so a fibre of size at most `m` has mass at
  most `m / |α|` (`toMeasure_real_uniformPMF_fiber_le`).
* The same facts for `uniformPMF`: `uniformPMF_map_equiv`, `uniformPMF_map_not`,
  `uniformPMF_map_fst`, `uniformPMF_map_snd`, `uniformPMF_bind_map_mk` (independent
  uniform draws are uniform on the product), `pure_eq_uniformPMF` on a
  subsingleton, and `pmf_map_equiv_apply`. -/

@[expose] public section

namespace WeightedMeans.Foundations.Probability

open Finset WeightedMeans.Foundations.Decision

variable {α β : Type*} [Fintype α] [Fintype β]

section Vector

/-- Reindexing the uniform vector along an equivalence gives the uniform vector. -/
theorem uniformVec_comp_equiv (e : α ≃ β) : uniformVec β ∘ e = uniformVec α := by
  funext a
  simp [Fintype.card_congr e]

omit [Fintype β] in
/-- The image mass of the uniform vector at `b` is the fibre size over `|α|`. -/
theorem pushMass_uniformVec_apply [DecidableEq β] (f : α → β) (b : β) :
    pushMass f (uniformVec α) b = (univ.filter (fun a => f a = b)).card / (Fintype.card α : ℝ) := by
  rw [pushMass, ← Finset.sum_filter]
  simp only [uniformVec_apply, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A map whose fibres all have the same positive size carries the uniform law to
the uniform law. -/
theorem pushMass_uniformVec_of_card_fiber [DecidableEq β] (f : α → β) {c : ℕ} (hc : 0 < c)
    (fiber : ∀ b, (univ.filter (fun a => f a = b)).card = c) :
    pushMass f (uniformVec α) = uniformVec β := by
  have card : Fintype.card α = c * Fintype.card β := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl (fun b _ => fiber b),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  funext b
  rw [pushMass_uniformVec_apply, fiber, uniformVec_apply, card, Nat.cast_mul, ← div_div,
    div_self hc']

/-- An equivalence carries the uniform vector to the uniform vector. -/
theorem pushMass_uniformVec_equiv [DecidableEq β] (e : α ≃ β) :
    pushMass e (uniformVec α) = uniformVec β :=
  pushMass_uniformVec_of_card_fiber e one_pos fun b =>
    Finset.card_eq_one.2 ⟨e.symm b, by ext a; simp [Equiv.eq_symm_apply]⟩

/-- Negation carries the uniform vector on `Bool` to itself. -/
theorem pushMass_not_uniformVec : pushMass Bool.not (uniformVec Bool) = uniformVec Bool :=
  pushMass_uniformVec_equiv ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- Negation carries the fair coin to itself. -/
theorem pushMass_not_fairCoin : pushMass Bool.not fairCoin = fairCoin := by
  rw [fairCoin_eq_uniformVec, pushMass_not_uniformVec]

/-- The uniform vector on a product is the product of the uniform vectors. -/
theorem uniformVec_prod_apply (z : α × β) :
    uniformVec (α × β) z = uniformVec α z.1 * uniformVec β z.2 := by
  simp only [uniformVec_apply, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv]

/-- The first marginal of the uniform vector on a product is uniform. -/
theorem pushMass_fst_uniformVec [DecidableEq α] [Nonempty β] :
    pushMass Prod.fst (uniformVec (α × β)) = uniformVec α := by
  funext a
  rw [pushMass_uniformVec_apply]
  have fiber : (univ.filter (fun z : α × β => z.1 = a)).card = Fintype.card β := by
    rw [show univ.filter (fun z : α × β => z.1 = a) = ({a} : Finset α) ×ˢ (univ : Finset β) by
      ext ⟨x, y⟩; simp [eq_comm]]
    simp
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fiber, Fintype.card_prod, uniformVec_apply, Nat.cast_mul, mul_comm, ← div_div,
    div_self hβ]

/-- The second marginal of the uniform vector on a product is uniform. -/
theorem pushMass_snd_uniformVec [DecidableEq β] [Nonempty α] :
    pushMass Prod.snd (uniformVec (α × β)) = uniformVec β := by
  classical
  have h : (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β := rfl
  rw [h, ← pushMass_comp, pushMass_uniformVec_equiv, pushMass_fst_uniformVec]

/-- The uniform law on a finite product of finite types is the product of the
coordinate uniform laws. -/
theorem tensor_uniformVec {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] : tensor (fun i => uniformVec (V i)) = uniformVec (∀ i, V i) := by
  funext r
  simp only [tensor, uniformVec_apply, Fintype.card_pi, Nat.cast_prod, one_div,
    Finset.prod_inv_distrib]

/-- Independent fair coins are uniform on `ι → Bool`. -/
theorem tensor_fairCoin {ι : Type*} [Fintype ι] [DecidableEq ι] :
    tensor (fun _ : ι => fairCoin) = uniformVec (ι → Bool) := by
  rw [fairCoin_eq_uniformVec]
  exact tensor_uniformVec

/-- Restricting a uniformly drawn dependent function to the coordinates satisfying
a predicate gives a uniformly drawn function on those coordinates. -/
theorem pushMass_restrict_uniformVec {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] (P : ι → Prop)
    [DecidablePred P] :
    pushMass (fun (w : ∀ i, V i) (i : {i // P i}) => w i) (uniformVec (∀ i, V i)) =
      uniformVec (∀ i : {i // P i}, V i) := by
  let e := Equiv.piEquivPiSubtypeProd P V
  have hcomp : (fun (w : ∀ i, V i) (i : {i // P i}) => w i) = Prod.fst ∘ e := rfl
  rw [hcomp, ← pushMass_comp, pushMass_uniformVec_equiv, pushMass_fst_uniformVec]

end Vector

section Expectation

/-- Uniform expectation is invariant under reindexing by an equivalence. -/
theorem expectation_uniformVec_comp_equiv (e : α ≃ β) (f : β → ℝ) :
    expectation (uniformVec α) (f ∘ e) = expectation (uniformVec β) f := by
  rw [expectation_uniformVec, expectation_uniformVec, Fintype.card_congr e]
  congr 1
  exact Equiv.sum_comp e f

/-- Uniform expectation on a product is the iterated uniform expectation. -/
theorem expectation_uniformVec_prod (f : α × β → ℝ) :
    expectation (uniformVec (α × β)) f =
      expectation (uniformVec α) (fun a => expectation (uniformVec β) (fun b => f (a, b))) := by
  simp only [expectation_uniformVec, Fintype.sum_prod_type, ← Finset.sum_div,
    Fintype.card_prod, Nat.cast_mul, div_div, mul_comm]

end Expectation

section PMF

/-- `PMF.map` along an equivalence reads the mass at the preimage. -/
theorem pmf_map_equiv_apply {A B : Type*} (μ : PMF A) (e : A ≃ B) (a : A) :
    (μ.map e) (e a) = μ a := by
  classical
  rw [PMF.map_apply]
  simp [e.apply_eq_iff_eq]

variable [Nonempty α] [Nonempty β]

private theorem uniformPMF_ext_ofPMF {γ : Type*} [Fintype γ] [Nonempty γ] {μ : PMF γ}
    (h : ofPMF μ = uniformVec γ) : μ = uniformPMF γ :=
  ofPMF_injective (h.trans ofPMF_uniformPMF.symm)

/-- An equivalence carries the uniform `PMF` to the uniform `PMF`. -/
theorem uniformPMF_map_equiv (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  classical
  exact uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_uniformVec_equiv])

/-- A map whose fibres all have the same positive size carries the uniform `PMF` to the
uniform `PMF`. -/
theorem uniformPMF_map_of_card_fiber [DecidableEq β] (f : α → β) {c : ℕ} (hc : 0 < c)
    (fiber : ∀ b, (univ.filter (fun a => f a = b)).card = c) :
    (uniformPMF α).map f = uniformPMF β :=
  uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_uniformVec_of_card_fiber f hc fiber])

/-- A map whose fibres all have the same size carries the uniform `PMF` to the uniform
`PMF`; the common size is positive because the domain is nonempty. -/
theorem uniformPMF_map_of_fiber_card_eq [DecidableEq β] (f : α → β)
    (same : ∀ b b', (univ.filter (fun a => f a = b)).card = (univ.filter (fun a => f a = b')).card) :
    (uniformPMF α).map f = uniformPMF β := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine uniformPMF_map_of_card_fiber f (c := (univ.filter (fun x => f x = f a)).card)
    (Finset.card_pos.2 ⟨a, by simp⟩) fun b => same b (f a)

/-- A surjective additive homomorphism of finite groups carries the uniform `PMF` to the
uniform `PMF`: every fibre is a translate of the kernel. -/
theorem uniformPMF_map_of_surjective_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (onto : Function.Surjective f) :
    (uniformPMF G).map f = uniformPMF H := by
  classical
  have fiber (y : H) : (univ.filter (fun x => f x = y)).card = Fintype.card f.ker := by
    obtain ⟨g, hg⟩ := onto y
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.val - g, by simp [x.property, hg]⟩
        invFun := fun x => ⟨x.val + g, by simp [show f x.val = 0 from x.property, hg]⟩
        left_inv := fun x => Subtype.ext (sub_add_cancel x.val g)
        right_inv := fun x => Subtype.ext (add_sub_cancel_right x.val g) }
  exact uniformPMF_map_of_card_fiber f Fintype.card_pos fiber

/-- The uniform `PMF` gives a finite set its size over `|α|`. -/
theorem toMeasure_real_uniformPMF_apply [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
    [Fintype s] :
    (uniformPMF α).toMeasure.real s = Fintype.card s / Fintype.card α := by
  rw [MeasureTheory.measureReal_def, toMeasure_uniformPMF_apply s hs, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- A fibre of size at most `m` has uniform mass at most `m / |α|`. -/
theorem toMeasure_real_uniformPMF_fiber_le [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {B : Type*} (f : α → B) (b : B) (m : ℕ) [Fintype {u : α // f u = b}]
    (size : Fintype.card {u : α // f u = b} ≤ m) :
    (uniformPMF α).toMeasure.real (f ⁻¹' {b}) ≤ (m : ℝ) / Fintype.card α := by
  let _ : Fintype ↑(f ⁻¹' {b} : Set α) := ‹Fintype {u : α // f u = b}›
  rw [toMeasure_real_uniformPMF_apply _ MeasurableSet.of_discrete]
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)

/-- Negation carries the fair coin to itself. -/
theorem uniformPMF_map_not : (uniformPMF Bool).map Bool.not = uniformPMF Bool :=
  uniformPMF_map_equiv ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- The first marginal of the uniform `PMF` on a product is uniform. -/
theorem uniformPMF_map_fst : (uniformPMF (α × β)).map Prod.fst = uniformPMF α := by
  classical
  exact uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_fst_uniformVec])

/-- The second marginal of the uniform `PMF` on a product is uniform. -/
theorem uniformPMF_map_snd : (uniformPMF (α × β)).map Prod.snd = uniformPMF β := by
  classical
  exact uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_snd_uniformVec])

/-- Independent uniform draws are uniform on the product. -/
theorem uniformPMF_bind_map_mk :
    (uniformPMF α).bind (fun a => (uniformPMF β).map (Prod.mk a)) = uniformPMF (α × β) := by
  classical
  ext x
  have one (a : α) : ((uniformPMF β).map (Prod.mk a)) x =
      if x.1 = a then uniformPMF β x.2 else 0 := by
    rw [PMF.map_apply]
    by_cases eq : x.1 = a <;> simp [Prod.ext_iff, eq]
  have hbind : ((uniformPMF α).bind fun a => (uniformPMF β).map (Prod.mk a)) x =
      uniformPMF α x.1 * uniformPMF β x.2 := by
    rw [PMF.bind_apply]
    simp_rw [one, mul_ite, mul_zero]
    simp
  rw [hbind, uniformPMF_apply, uniformPMF_apply, uniformPMF_apply, Fintype.card_prod,
    Nat.cast_mul, ENNReal.mul_inv] <;> simp

/-- On a subsingleton the point mass is the uniform `PMF`. -/
theorem pure_eq_uniformPMF [Subsingleton α] (a : α) : PMF.pure a = uniformPMF α := by
  let := uniqueOfSubsingleton a
  ext x
  rw [Subsingleton.elim x a, PMF.pure_apply, uniformPMF_apply, Fintype.card_unique]
  simp

end PMF

end WeightedMeans.Foundations.Probability
