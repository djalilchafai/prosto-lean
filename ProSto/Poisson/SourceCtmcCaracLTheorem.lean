import ProSto.Poisson.SourceCtmcGeneratorDefinition

/-! Source bindings for theorem `carac-L` of ch-poisson.tex (lines 1614–1635)
and for the first item and the beginning of the second item of remark
`horcomp` (lines 1803–1806).  All statements concern the actual process of the
accepted original construction; conditioning on `{S_n < ∞, X_{S_n} = x}` is
the normalized restriction (with the usual positive-mass requirement). -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The conditioning event `{S_n < ∞, X_{S_n} = x}`. -/
abbrev sourceGenEndpointEvent (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E) : Set Ω :=
  sourceCtmcActualJumpEndpointEvent C.chain C.waits n x

/-- The probability conditioned on `{S_n < ∞, X_{S_n} = x}`. -/
abbrev sourceGenConditioned (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E) : Measure Ω :=
  sourceCtmcActualJumpConditionedMeasure C.chain C.waits n x

/-- `carac-L` (i), line 1617: almost surely `S_n` increases to `T_∞`. -/
theorem source_carac_L_i (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, Monotone (fun n => sourceGenJumpTime C n ω) ∧
      Tendsto (fun n => sourceGenJumpTime C n ω) atTop (𝓝 (sourceGenExplosionTime C ω)) :=
  (carac_L_full_source_theorem (Ω' := Ω) C).1

theorem sourceGenConditioned_absolutelyContinuous (C : SourceCtmcOriginalConstruction Ω E)
    (n : ℕ) (x : E) : sourceGenConditioned C n x ≪ C.chain.measure :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

/-- `carac-L` (ii), lines 1618–1619: conditioning on `{S_n < ∞, X_{S_n} = x}`
(of positive probability) is a probability measure carried by that event. -/
theorem source_carac_L_ii_conditioning (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) :
    sourceGenConditioned C n x =
      (C.chain.measure (sourceGenEndpointEvent C n x))⁻¹ •
        C.chain.measure.restrict (sourceGenEndpointEvent C n x) ∧
    IsProbabilityMeasure (sourceGenConditioned C n x) ∧
    ∀ᵐ ω ∂sourceGenConditioned C n x,
      sourceGenJumpTime C n ω ≠ ∞ ∧ C.path ω (sourceGenJumpTime C n ω).toNNReal = x := by
  let _ := C.chain.probability
  have hfin : C.chain.measure (sourceGenEndpointEvent C n x) ≠ ∞ := measure_ne_top _ _
  have hnull : NullMeasurableSet (sourceGenEndpointEvent C n x) C.chain.measure :=
    (sourceCtmcEmbeddedEndpointEvent_measurable C.chain n x).nullMeasurableSet.congr
      (sourceCtmcActualJumpEndpointEvent_ae_eq C.chain C.waits C.rate C.rate_pos C.wait_law
        C.nonexplosion n x).symm
  refine ⟨rfl, ⟨?_⟩, ?_⟩
  · change ((C.chain.measure (sourceGenEndpointEvent C n x))⁻¹ •
      C.chain.measure.restrict (sourceGenEndpointEvent C n x)) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos hfin]
  · have h : ∀ᵐ ω ∂C.chain.measure.restrict (sourceGenEndpointEvent C n x),
        ω ∈ sourceGenEndpointEvent C n x := ae_restrict_mem₀ hnull
    exact (Measure.smul_absolutelyContinuous).ae_le h

/-- `carac-L` (ii)(a), lines 1621–1622: if `Q(x,x) = 0` then, conditionally
on `{S_n < ∞, X_{S_n} = x}`, `S_{n+1} = ∞` (`x` is absorbing). -/
theorem source_carac_L_ii_a (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : C.generator x x = 0) :
    ∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω = ∞ :=
  ((carac_L_full_source_theorem (Ω' := Ω) C).2.1 n x hpos).1 hx

/-- `carac-L` (ii)(b), lines 1623–1625: if `Q(x,x) ≠ 0` then, conditionally
on `{S_n < ∞, X_{S_n} = x}`, `S_{n+1} < ∞` almost surely and `S_{n+1} − S_n`
and `X_{S_{n+1}}` are independent. -/
theorem source_carac_L_ii_b_finite_independent (C : SourceCtmcOriginalConstruction Ω E)
    (n : ℕ) (x : E) (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0)
    (hx : C.generator x x ≠ 0) :
    (∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω ≠ ∞) ∧
    IndepFun (sourceCtmcActualHoldingDuration C.chain C.waits n)
      (sourceCtmcActualNextJumpState C.chain C.waits n) (sourceGenConditioned C n x) := by
  obtain ⟨-, h1, h2, -, -⟩ := ((carac_L_full_source_theorem (Ω' := Ω) C).2.1 n x hpos).2 hx
  exact ⟨h1, h2⟩

/-- `carac-L` (ii)(b), lines 1626–1630: conditionally on
`{S_n < ∞, X_{S_n} = x}` with `Q(x,x) ≠ 0`, `S_{n+1} − S_n ∼ Exp(−Q(x,x))` and
`P(X_{S_{n+1}} = y) = −Q(x,y)/Q(x,x)` for every `y ≠ x`. -/
theorem source_carac_L_ii_b_laws (C : SourceCtmcOriginalConstruction Ω E)
    (n : ℕ) (x : E) (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0)
    (hx : C.generator x x ≠ 0) :
    IsProbabilityMeasure (sourceGenConditioned C n x) ∧
    HasLaw (sourceCtmcActualHoldingDuration C.chain C.waits n) (expMeasure (-C.generator x x))
      (sourceGenConditioned C n x) ∧
    ∀ y : E, y ≠ x → sourceGenConditioned C n x
      {ω | sourceCtmcActualNextJumpState C.chain C.waits n ω = y} =
        ENNReal.ofReal (-C.generator x y / C.generator x x) := by
  obtain ⟨h0, -, -, h3, h4⟩ := ((carac_L_full_source_theorem (Ω' := Ω) C).2.1 n x hpos).2 hx
  exact ⟨h0, h3, h4⟩

/-- `carac-L`, lines 1632–1633: the law of the whole trajectory
`(X_t)_{t ≥ 0}` depends on `(λ, P)` only through `Q` (for a fixed initial law). -/
theorem source_carac_L_path_law_only_Q (C : SourceCtmcOriginalConstruction Ω E)
    (D : SourceCtmcOriginalConstruction Ω' E) (hν : C.chain.initialLaw = D.chain.initialLaw)
    (hQ : C.generator = D.generator) :
    C.chain.measure.map C.path = D.chain.measure.map D.path :=
  (carac_L_full_source_theorem C).2.2 D hν hQ

/-- Pathwise fact on the good event: the state at a finite jump time `S_{n+1}`
differs from the state at `S_n`. -/
theorem source_gen_next_state_ne_ae (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, ∀ n, sourceGenJumpTime C (n+1) ω ≠ ∞ →
      C.path ω (sourceGenJumpTime C (n+1) ω).toNNReal ≠
        C.path ω (sourceGenJumpTime C n ω).toNNReal := by
  let _ := C.chain.probability
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae C.chain C.waits C.rate C.rate_pos
    C.wait_law C.nonexplosion, sourceCtmc_waits_positive_ae C.chain.measure
    (fun k ω => C.chain.trajectory ω k) C.waits C.rate C.rate_pos C.wait_law,
    C.nonexplosion] with ω he hp ht
  intro n hfin
  have hb := sourceCtmc_arrivals_unbounded (fun k ω => C.chain.trajectory ω k) C.waits ω hp ht
  set w := fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω
  have hpath : C.path ω = sourceCtmcClockPath (C.chain.trajectory ω) w := rfl
  simp only [sourceGenJumpTime, he] at hfin ⊢
  change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) (n+1)) ≠ ∞ at hfin
  change C.path ω (sourceCtmcClockAt w (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) (n+1))).toNNReal ≠
    C.path ω (sourceCtmcClockAt w (sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n)).toNNReal
  cases hv : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) (n+1) with
  | top => rw [hv] at hfin; simp [sourceCtmcClockAt] at hfin
  | coe v =>
    cases hu : sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n with
    | top =>
      have hle := sourceCtmcEmbeddedIndex_monotone (C.chain.trajectory ω) (Nat.le_succ n)
      rw [hu, hv] at hle
      exact absurd hle (by simp)
    | coe u =>
      erw [sourceCtmcClockAt_eq_arrivalNN w hp v, sourceCtmcClockAt_eq_arrivalNN w hp u]
      rw [ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, hpath,
        sourceCtmcClockPath_at_arrival _ w hp hb v, sourceCtmcClockPath_at_arrival _ w hp hb u]
      exact sourceCtmcEmbeddedIndex_next_state_ne _ n u v hu hv

/-- Remark `horcomp`, lines 1803–1804: if `Q(x,x) = 0`, `x` is absorbing and
the process becomes constant: conditionally on `{S_n < ∞, X_{S_n} = x}`,
almost surely `X_t = x` for every `t ≥ S_n`. -/
theorem source_horcomp_absorbing_constant (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : C.generator x x = 0) :
    ∀ᵐ ω ∂sourceGenConditioned C n x, ∀ t : ℝ≥0, sourceGenJumpTime C n ω ≤ (t : ℝ≥0∞) →
      C.path ω t = x := by
  filter_upwards [source_carac_L_ii_a C n x hpos hx,
    (source_carac_L_ii_conditioning C n x hpos).2.2] with ω hinf ⟨hfin, hX⟩ t ht
  rcases ht.lt_or_eq with hlt | heq
  · by_contra hne
    have hmem : t ∈ {t : ℝ≥0 | sourceGenJumpTime C n ω < (t : ℝ≥0∞) ∧
        C.path ω t ≠ C.path ω (sourceGenJumpTime C n ω).toNNReal} := ⟨hlt, by rw [hX]; exact hne⟩
    have hle : sourceGenJumpTime C (n+1) ω ≤ (t : ℝ≥0∞) := by
      rw [(source_gen_jump_times_definition C ω).2.1 n]
      exact iInf_le_of_le ⟨t, hmem⟩ le_rfl
    rw [hinf] at hle
    exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  · have : t = (sourceGenJumpTime C n ω).toNNReal := by rw [heq]; simp
    rw [this, hX]

/-- Remark `horcomp`, lines 1805–1806: if `Q(x,x) ≠ 0`, `x` is not absorbing
and the process jumps in finite time to a state `y ≠ x`: conditionally on
`{S_n < ∞, X_{S_n} = x}`, almost surely `S_{n+1} < ∞` and `X_{S_{n+1}} ≠ x`. -/
theorem source_horcomp_nonabsorbing_jump (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : C.generator x x ≠ 0) :
    ∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω ≠ ∞ ∧
      C.path ω (sourceGenJumpTime C (n+1) ω).toNNReal ≠ x := by
  filter_upwards [(source_carac_L_ii_b_finite_independent C n x hpos hx).1,
    (source_carac_L_ii_conditioning C n x hpos).2.2,
    (sourceGenConditioned_absolutelyContinuous C n x).ae_le (source_gen_next_state_ne_ae C)]
    with ω hfin ⟨_, hX⟩ hne
  exact ⟨hfin, hX ▸ hne n hfin⟩

end ProSto.Poisson
