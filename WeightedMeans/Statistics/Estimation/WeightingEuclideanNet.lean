module

public import WeightedMeans.Statistics.Estimation.WeightingEuclideanChi

@[expose] public section

/-! # Finite approximations to Gaussian direction rounding

The normalized Gaussian direction and its mean length are classical in
rank-constrained semidefinite rounding (Briët, de Oliveira Filho and Vallentin,
2010, Theorem 1). A finite net here ensures that even an arbitrary method of
estimation receives only finitely many possible inputs. Only the expected
inner product with the unrounded vector matters.
-/

noncomputable section

namespace WeightedMeans.Statistics.Estimation.EuclideanMean

open Matrix MeasureTheory ProbabilityTheory Real
open WeightedMeans.Foundations.Decision WeightedMeans.Foundations.Probability
open scoped RealInnerProductSpace

universe u v w

open Filter Topology

/-- A Borel choice among finitely many unit vectors. -/
structure Quantizer (k : ℕ) where
  choose : Score k → Score k
  measurable : Measurable choose
  finite : (Set.range choose).Finite
  unit : ∀ z, ‖choose z‖ = 1

namespace Quantizer

variable {k : ℕ}

/-- The trace of the cross moment with a standard Gaussian vector. -/
def factor (q : Quantizer k) : ℝ :=
  ∫ z, ⟪q.choose z, z⟫ ∂stdGaussian (Score k)

theorem integrable (q : Quantizer k) :
    Integrable (fun z => ⟪q.choose z, z⟫) (stdGaussian (Score k)) := by
  refine (IsGaussian.integrable_id (μ := stdGaussian (Score k))).norm.mono'
    ((continuous_fst.inner continuous_snd).measurable.comp
      (q.measurable.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  simpa [q.unit] using norm_inner_le_norm (𝕜 := ℝ) (q.choose z) z

theorem factor_le (q : Quantizer k) : q.factor ≤ chiMean k := by
  refine integral_mono q.integrable (IsGaussian.integrable_id (μ := stdGaussian (Score k))).norm
    fun z => ?_
  exact (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, q.unit] using norm_inner_le_norm (𝕜 := ℝ) (q.choose z) z)

/-- A finite net and the first satisfactory vertex give a measurable choice.
The value at the origin is immaterial, but it must also be a unit vector. -/
theorem exists_near (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Quantizer k, (1 - ε) * chiMean k ≤ q.factor := by
  classical
  let S := Metric.sphere (0 : Score k) 1
  obtain ⟨T, hT, fin, cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0 : Score k) 1).totallyBounded ε hε
  have near (x : Score k) (hx : x ∈ S) : ∃ y ∈ T, ‖x - y‖ < ε := by
    simpa only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm, exists_prop] using cover hx
  have ne : T.Nonempty := by
    obtain ⟨y, hy, -⟩ := near (EuclideanSpace.single ⟨0, hk⟩ 1) (by
      simp [S])
    exact ⟨y, hy⟩
  obtain ⟨u, hu⟩ := fin.countable.exists_eq_range ne
  have unit (n : ℕ) : ‖u n‖ = 1 := by
    have h : u n ∈ T := hu.symm ▸ Set.mem_range_self n
    simpa [Metric.mem_sphere] using hT h
  let ok (x : Score k) (n : ℕ) := (1 - ε) * ‖x‖ ≤ ⟪u n, x⟫
  have good (x : Score k) : ∃ n, ok x n := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [ok, hx]⟩
    have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let v := ‖x‖⁻¹ • x
    obtain ⟨y, hy, close⟩ := near v (by
      simp [S, v, norm_smul, hx'.ne'])
    rw [hu] at hy
    obtain ⟨n, rfl⟩ := hy
    have hv : ⟪v, x⟫ = ‖x‖ := by
      unfold v
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (norm_inner_le_norm (𝕜 := ℝ) (v - u n) x))
    rw [inner_sub_left, hv] at h
    exact ⟨n, by unfold ok; nlinarith [mul_le_mul_of_nonneg_right close.le hx'.le]⟩
  let q : Quantizer k :=
    { choose := fun x => u (Nat.find (good x))
      measurable := (measurable_of_countable u).comp (measurable_find good fun n =>
        measurableSet_le (by fun_prop) (by fun_prop))
      finite := fin.subset (by
        rintro _ ⟨x, rfl⟩
        rw [hu]
        exact Set.mem_range_self _)
      unit := fun _ => unit _ }
  refine ⟨q, ?_⟩
  rw [chiMean, ← integral_const_mul]
  exact integral_mono ((IsGaussian.integrable_id (μ := stdGaussian (Score k))).norm.const_mul _)
    q.integrable (fun x => Nat.find_spec (good x))

/-- No passage to a limit inside a general method of estimation is needed. -/
theorem exists_sequence (hk : 0 < k) :
    ∃ q : ℕ → Quantizer k, Tendsto (fun n => (q n).factor) atTop (𝓝 (chiMean k)) := by
  choose q hq using fun n : ℕ => exists_near hk (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have lower := h.mul_const (chiMean k)
  simp only [sub_zero, one_mul] at lower
  exact ⟨q, tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds
    hq fun n => (q n).factor_le⟩

/-- Round and rescale one row, including at zero variance. -/
def row (q : Quantizer k) (d : ℝ) (x : Fin k → ℝ) : Score k :=
  √d • q.choose (WithLp.toLp 2 fun t => x t / √d)

theorem row_sq (q : Quantizer k) {d : ℝ} (hd : 0 ≤ d) (x : Fin k → ℝ) :
    ‖q.row d x‖ ^ 2 = d := by
  simp [row, norm_smul, q.unit, sq_sqrt hd]

theorem measurable_row (q : Quantizer k) (d : ℝ) : Measurable (q.row d) := by
  unfold row
  have h : Measurable (fun x : Fin k → ℝ => (WithLp.toLp 2 fun t => x t / √d : Score k)) := by
    fun_prop
  exact (measurable_const (a := √d)).smul (q.measurable.comp h)

theorem finite_row (q : Quantizer k) (d : ℝ) : (Set.range (q.row d)).Finite := by
  refine (q.finite.image (fun z => √d • z)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ⟨_, rfl⟩, rfl⟩

/-- An arbitrary real function of the observed rounded rows is measurable and
bounded. In particular it can be any coordinate of any method of estimation. -/
theorem method (q : Quantizer k) {S : Type*} [Fintype S] (s : S → ℝ)
    (Q : (S → Score k) → ℝ) :
    Measurable (fun x : S → Fin k → ℝ => Q fun l => q.row (s l) (x l)) ∧
      ∃ B, ∀ x : S → Fin k → ℝ, ‖Q fun l => q.row (s l) (x l)‖ ≤ B := by
  let φ (x : S → Fin k → ℝ) (l : S) := q.row (s l) (x l)
  have meas : Measurable φ := .of_eval fun l =>
    (q.measurable_row _).comp (measurable_pi_apply l)
  have fin : (Set.range φ).Finite := by
    refine (Set.Finite.pi' fun l : S => q.finite_row (s l)).subset ?_
    rintro _ ⟨z, rfl⟩ l
    exact ⟨_, rfl⟩
  have := fin.fintype
  let f : Set.range φ → ℝ := fun v => Q v.1
  obtain ⟨B, hB⟩ := (Set.finite_range fun v => ‖f v‖).bddAbove
  have ψ : Measurable (fun z => (⟨φ z, z, rfl⟩ : Set.range φ)) := meas.subtype_mk
  exact ⟨(measurable_of_finite f).comp ψ, B, fun z => hB ⟨⟨_, z, rfl⟩, rfl⟩⟩

end Quantizer

end WeightedMeans.Statistics.Estimation.EuclideanMean
