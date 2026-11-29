import ProSto.Poisson.SourceCtmcCaracLTheorem
import ProSto.Poisson.GeometricGammaMixture

/-! Source bindings for the proof of theorem `carac-L`, ch-poisson.tex lines
1685–1740, for the actual process of the accepted original construction.

* `T_n` (sum of the first `n` holding times) and `Z_n` are those of the
  construction; `U_n` are the jump indices of `(Z_n)` (`sourceCtmcEmbeddedIndex`,
  valued in `ℕ ∪ {∞}`);
* "sachant `{Z_{U_n} = x}`" is the normalized restriction to
  `{U_n < ∞, Z_{U_n} = x}` (`sourceMarkovConditionedMeasure`), and
  "sachant `{X_{S_n} = x}`" the normalized restriction to `{S_n < ∞, X_{S_n} = x}`. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The jump indices `U_n` of the embedded chain `(Z_n)`. -/
abbrev sourceEmbeddedJumpIndex (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) : WithTop ℕ :=
  sourceCtmcEmbeddedIndex (C.chain.trajectory ω) n

/-- The construction's times `T_n`: the sum of the first `n` holding times. -/
abbrev sourceGenClockTime (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, sourceCtmcHolding (fun k ω => C.chain.trajectory ω k) C.waits k ω

/-- `U_{n+1} − U_n` (on `{U_{n+1} < ∞}`). -/
def sourceEmbeddedExitIncrement (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) : ℕ :=
  (sourceEmbeddedJumpIndex C (n+1) ω).untopD 0 - (sourceEmbeddedJumpIndex C n ω).untopD 0

/-- `Z_{U_{n+1}}` (on `{U_{n+1} < ∞}`). -/
def sourceEmbeddedExitState (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (ω : Ω) : E :=
  C.chain.trajectory ω ((sourceEmbeddedJumpIndex C (n+1) ω).untopD 0)

/-- Conditioning on `{U_n < ∞, Z_{U_n} = x}`. -/
abbrev sourceEmbeddedConditioned (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E) : Measure Ω :=
  sourceMarkovConditionedMeasure C.chain (sourceEmbeddedJumpIndex C n) x

theorem sourceGenClockTime_eq_ofReal (C : SourceCtmcOriginalConstruction Ω E) (ω : Ω)
    (hp : ∀ k, 0 < sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) (n : ℕ) :
    sourceGenClockTime C n ω = ENNReal.ofReal
      (sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω) n) := by
  unfold sourceGenClockTime sourcePoissonArrival sourceCtmcHolding
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => (hp k).le)]

/-- Proof, lines 1686–1690: almost surely `T_n ≤ S_n` for every `n`, and
`S_n ↗ T_∞`. -/
theorem source_carac_L_proof_clock_le_jump (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ᵐ ω ∂C.chain.measure, ∀ n, sourceGenClockTime C n ω ≤ sourceGenJumpTime C n ω) ∧
    ∀ᵐ ω ∂C.chain.measure, Monotone (fun n => sourceGenJumpTime C n ω) ∧
      Tendsto (fun n => sourceGenJumpTime C n ω) atTop (𝓝 (sourceGenExplosionTime C ω)) := by
  let _ := C.chain.probability
  refine ⟨?_, source_carac_L_i C⟩
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae C.chain C.waits C.rate C.rate_pos
    C.wait_law C.nonexplosion, sourceCtmc_waits_positive_ae C.chain.measure
    (fun k ω => C.chain.trajectory ω k) C.waits C.rate C.rate_pos C.wait_law] with ω he hp n
  rw [sourceGenClockTime_eq_ofReal C ω hp n, sourceGenJumpTime, he n]
  exact sourceCtmcEmbeddedClock_lower _ _ hp n

/-- Proof, lines 1691–1693: the jump indices of `(Z_n)` satisfy `U_0 = 0`
and `U_{n+1} = inf{m > U_n : Z_m ≠ Z_{U_n}}` (with `inf ∅ = ∞`, and `U_{n+1} = ∞`
when `U_n = ∞`). -/
theorem source_carac_L_proof_discrete_jump_indices (z : ℕ → E) (n : ℕ) :
    sourceCtmcEmbeddedIndex z 0 = 0 ∧
    (sourceCtmcEmbeddedIndex z n = ⊤ → sourceCtmcEmbeddedIndex z (n+1) = ⊤) ∧
    ∀ u : ℕ, sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ) →
      sourceCtmcEmbeddedIndex z (n+1) =
        if h : ∃ m, u < m ∧ z m ≠ z u then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤ := by
  refine ⟨sourceCtmcEmbeddedIndex_zero z, fun h => ?_, fun u hu => ?_⟩
  · have := sourceCtmcEmbeddedIndex_monotone z (Nat.le_succ n)
    rw [h] at this; exact top_le_iff.mp this
  · split_ifs with h
    · cases hv : sourceCtmcEmbeddedIndex z (n+1) with
      | top =>
        exfalso
        obtain ⟨hlt, hne⟩ := Nat.find_spec h
        exact hne (sourceCtmcEmbeddedIndex_constant_before_next z n u _ hu hlt.le
          (by rw [hv]; exact WithTop.coe_lt_top _))
      | coe v =>
        have huv := sourceCtmcEmbeddedIndex_strict_of_finite_next z n u v hu hv
        have hne := sourceCtmcEmbeddedIndex_next_state_ne z n u v hu hv
        congr 1
        apply le_antisymm
        · by_contra hlt; push Not at hlt
          obtain ⟨hlt', hne'⟩ := Nat.find_spec h
          exact hne' (sourceCtmcEmbeddedIndex_constant_before_next z n u _ hu hlt'.le
            (by rw [hv]; exact WithTop.coe_lt_coe.mpr hlt))
        · exact Nat.find_min' h ⟨huv, hne⟩
    · push Not at h
      cases hv : sourceCtmcEmbeddedIndex z (n+1) with
      | top => rfl
      | coe v =>
        exact absurd (h v (sourceCtmcEmbeddedIndex_strict_of_finite_next z n u v hu hv))
          (sourceCtmcEmbeddedIndex_next_state_ne z n u v hu hv)

/-- Pathwise description on the good event: if `U_n = u` then `S_n = T_u`,
`X_{S_n} = Z_u`, and `X_t = Z_u` for `t ∈ [S_n, S_{n+1})`. -/
theorem source_gen_jump_time_embedded_ae (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, ∀ n,
      sourceGenJumpTime C n ω = sourceCtmcClockAt
        (fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω)
        (sourceEmbeddedJumpIndex C n ω) ∧
      ∀ u : ℕ, sourceEmbeddedJumpIndex C n ω = (u : WithTop ℕ) →
        sourceGenJumpTime C n ω = sourceGenClockTime C u ω ∧
        C.path ω (sourceGenJumpTime C n ω).toNNReal = C.chain.trajectory ω u ∧
        ∀ t : ℝ≥0, sourceGenJumpTime C n ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < sourceGenJumpTime C (n+1) ω →
          C.path ω t = C.chain.trajectory ω u := by
  let _ := C.chain.probability
  filter_upwards [sourceCtmcActualJumpTime_eq_embedded_ae C.chain C.waits C.rate C.rate_pos
    C.wait_law C.nonexplosion, sourceCtmc_waits_positive_ae C.chain.measure
    (fun k ω => C.chain.trajectory ω k) C.waits C.rate C.rate_pos C.wait_law,
    C.nonexplosion] with ω he hp ht n
  have hb := sourceCtmc_arrivals_unbounded (fun k ω => C.chain.trajectory ω k) C.waits ω hp ht
  set w := fun k => sourceCtmcWait (fun k ω => C.chain.trajectory ω k) C.waits k ω
  have hpath : C.path ω = sourceCtmcClockPath (C.chain.trajectory ω) w := rfl
  have hS : ∀ m, sourceGenJumpTime C m ω = sourceCtmcClockAt w (sourceEmbeddedJumpIndex C m ω) :=
    fun m => he m
  refine ⟨hS n, fun u hu => ?_⟩
  have hSu : sourceGenJumpTime C n ω = (sourceCtmcArrivalNN w hp u : ℝ≥0∞) := by
    rw [hS n, hu]; exact sourceCtmcClockAt_eq_arrivalNN w hp u
  refine ⟨?_, ?_, fun t h1 h2 => ?_⟩
  · rw [hSu, sourceGenClockTime_eq_ofReal C ω hp u]
    exact ENNReal.ofReal_coe_nnreal.symm
  · rw [hSu, ENNReal.toNNReal_coe, hpath]
    exact sourceCtmcClockPath_at_arrival _ w hp hb u
  · rw [hpath]
    refine sourceCtmcClockPath_constant_before_next _ w hp hb n u hu t ?_ ?_
    · rw [hSu] at h1
      exact ENNReal.coe_le_coe.mp h1
    · exact lt_of_lt_of_eq h2 (he (n+1))

/-- Proof, lines 1702–1705: `X_{S_n} = Z_{U_n}` (on `{S_n < ∞}`), the process
stays equal to `X_{S_n} = Z_{U_n}` on `[S_n, S_{n+1})`, and conditionally on
`{X_{S_n} = x}` (with `Q(x,x) ≠ 0`), `S_{n+1} − S_n` and `X_{S_{n+1}}` are
independent. -/
theorem source_carac_L_proof_state_at_jump (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ᵐ ω ∂C.chain.measure, ∀ n, sourceGenJumpTime C n ω ≠ ∞ →
      sourceEmbeddedJumpIndex C n ω ≠ ⊤ ∧
      C.path ω (sourceGenJumpTime C n ω).toNNReal =
        C.chain.trajectory ω ((sourceEmbeddedJumpIndex C n ω).untopD 0) ∧
      ∀ t : ℝ≥0, sourceGenJumpTime C n ω ≤ (t : ℝ≥0∞) → (t : ℝ≥0∞) < sourceGenJumpTime C (n+1) ω →
        C.path ω t = C.path ω (sourceGenJumpTime C n ω).toNNReal) ∧
    ∀ n x, C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0 → C.generator x x ≠ 0 →
      IndepFun (sourceCtmcActualHoldingDuration C.chain C.waits n)
        (sourceCtmcActualNextJumpState C.chain C.waits n) (sourceGenConditioned C n x) := by
  refine ⟨?_, fun n x hpos hx => (source_carac_L_ii_b_finite_independent C n x hpos hx).2⟩
  filter_upwards [source_gen_jump_time_embedded_ae C] with ω h n hfin
  cases hu : sourceEmbeddedJumpIndex C n ω with
  | top =>
    exfalso; apply hfin; rw [(h n).1, hu]; rfl
  | coe u =>
    obtain ⟨-, h2, h3⟩ := (h n).2 u hu
    refine ⟨WithTop.coe_ne_top, by rw [h2]; rfl, fun t h1 h1' => ?_⟩
    rw [h3 t h1 h1', h2]

/-- Proof, lines 1707–1708: almost surely `S_n = T_{U_n}` (with `T_∞ = ∞`) for
every `n`; hence `S_{n+1} − S_n = T_{U_{n+1}} − T_{U_n}`. -/
theorem source_carac_L_proof_jump_time_clock (C : SourceCtmcOriginalConstruction Ω E) :
    ∀ᵐ ω ∂C.chain.measure, ∀ n,
      sourceGenJumpTime C n ω = (match sourceEmbeddedJumpIndex C n ω with
        | ⊤ => ∞
        | (u : ℕ) => sourceGenClockTime C u ω) ∧
      sourceGenJumpTime C (n+1) ω - sourceGenJumpTime C n ω =
        (match sourceEmbeddedJumpIndex C (n+1) ω with
          | ⊤ => ∞
          | (u : ℕ) => sourceGenClockTime C u ω) -
        (match sourceEmbeddedJumpIndex C n ω with
          | ⊤ => ∞
          | (u : ℕ) => sourceGenClockTime C u ω) := by
  have key : ∀ᵐ ω ∂C.chain.measure, ∀ n,
      sourceGenJumpTime C n ω = (match sourceEmbeddedJumpIndex C n ω with
        | ⊤ => ∞
        | (u : ℕ) => sourceGenClockTime C u ω) := by
    filter_upwards [source_gen_jump_time_embedded_ae C] with ω h n
    cases hu : sourceEmbeddedJumpIndex C n ω with
    | top => rw [(h n).1, hu]; rfl
    | coe u => exact ((h n).2 u hu).1
  filter_upwards [key] with ω h n
  exact ⟨h n, by rw [h n, h (n+1)]⟩

/-! ### Discrete exit law (lines 1694–1701) -/

/-- Proof, lines 1694–1701: conditionally on `{Z_{U_n} = x}` with
`P(x,x) < 1`, `U_{n+1} − U_n` and `Z_{U_{n+1}}` are independent,
`U_{n+1} − U_n ∼ Geo_{ℕ*}(1 − P(x,x))` and
`Z_{U_{n+1}} ∼ Σ_{y≠x} P(x,y)/(1 − P(x,x)) δ_y`. -/
theorem source_carac_L_proof_discrete_exit (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceMarkovEndpointEvent C.chain (sourceEmbeddedJumpIndex C n) x) ≠ 0)
    (hx : C.chain.transition x x < 1) :
    IsProbabilityMeasure (sourceEmbeddedConditioned C n x) ∧
    HasLaw (fun ω => (sourceEmbeddedExitIncrement C n ω, sourceEmbeddedExitState C n ω))
      (((geometricMeasure (sourceCtmcExitSuccess C.chain.transition C.chain.transition_row_sum x)).map
        (fun m : ℕ => m + 1)).prod (sourceCtmcDiscreteExitMeasure C.chain.transition x))
      (sourceEmbeddedConditioned C n x) ∧
    IndepFun (sourceEmbeddedExitIncrement C n) (sourceEmbeddedExitState C n)
      (sourceEmbeddedConditioned C n x) ∧
    HasLaw (sourceEmbeddedExitIncrement C n)
      ((geometricMeasure (sourceCtmcExitSuccess C.chain.transition C.chain.transition_row_sum x)).map
        (fun m : ℕ => m + 1)) (sourceEmbeddedConditioned C n x) ∧
    (sourceCtmcExitSuccess C.chain.transition C.chain.transition_row_sum x : ℝ) =
      1 - (C.chain.transition x x).toReal ∧
    HasLaw (sourceEmbeddedExitState C n) (sourceCtmcDiscreteExitMeasure C.chain.transition x)
      (sourceEmbeddedConditioned C n x) ∧
    ∀ y, sourceCtmcDiscreteExitMeasure C.chain.transition x {y} =
      if y = x then 0 else C.chain.transition x y / (1 - C.chain.transition x x) := by
  let S := C.chain
  let K := S.transition
  let hK := S.transition_row_sum
  let μ := sourceEmbeddedConditioned C n x
  have hμ : IsProbabilityMeasure μ :=
    sourceMarkovConditionedMeasure_probability S (sourceEmbeddedJumpIndex C n) x hpos
  let p := sourceCtmcExitSuccess K hK x
  have hp0 : p ≠ 0 := sourceCtmcExitSuccess_ne_zero K hK x hx
  let _ := sourceCtmcDiscreteExitMeasure_probability K hK x hx
  let _ := S.probability
  let _ := isProbabilityMeasure_expMeasure (C.rate_pos x)
  have hrestart := sourceCtmc_actual_embedded_restart_law S C.waits C.measurable_waits C.rate
    C.rate_pos C.wait_law C.independent_waits C.independent_chain_waits n x hpos
  let L := (canonicalSourceLawFrom K hK x).measure
  have hfst : HasLaw (fun ω => sourceCtmcEmbeddedShift n x (S.trajectory ω)) L μ :=
    (measurePreserving_fst.hasLaw).fun_comp hrestart
  have hpair := (sourceCtmc_actual_exit_pair_law K hK x hx).fun_comp hfst
  have hmapm : Measurable (Prod.map (fun m : ℕ => m + 1) (id : E → E)) :=
    (measurable_of_countable _).prodMap measurable_id
  have hsucc := (show HasLaw (Prod.map (fun m : ℕ => m + 1) (id : E → E))
      (((geometricMeasure p).prod (sourceCtmcDiscreteExitMeasure K x)).map
        (Prod.map (fun m : ℕ => m + 1) (id : E → E)))
      ((geometricMeasure p).prod (sourceCtmcDiscreteExitMeasure K x)) from
    ⟨hmapm.aemeasurable, rfl⟩).fun_comp hpair
  have hprod : ((geometricMeasure p).prod (sourceCtmcDiscreteExitMeasure K x)).map
      (Prod.map (fun m : ℕ => m + 1) (id : E → E)) =
      ((geometricMeasure p).map (fun m : ℕ => m + 1)).prod (sourceCtmcDiscreteExitMeasure K x) := by
    rw [← Measure.map_prod_map _ _ (measurable_of_countable _) measurable_id, Measure.map_id]
  rw [hprod] at hsucc
  -- a.e. identification with the actual increment and state
  have hgoodmeas : Measurable (fun z : ℕ → E => z 0 = x ∧ sourceCtmcFirstExitIndex z ≠ ⊤) := by
    apply measurableSet_setOfPred.mp
    exact ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
      (((measurableSet_singleton (⊤ : WithTop ℕ)).preimage sourceCtmcFirstExitIndex_measurable).compl)
  have hgood : ∀ᵐ ω ∂μ, sourceCtmcEmbeddedShift n x (S.trajectory ω) 0 = x ∧
      sourceCtmcFirstExitIndex (sourceCtmcEmbeddedShift n x (S.trajectory ω)) ≠ ⊤ :=
    (hfst.ae_iff hgoodmeas).mpr (sourceCtmc_canonical_exit_good_ae K hK x hx)
  have hfinite : ∀ᵐ ω ∂μ, sourceEmbeddedJumpIndex C n ω ≠ ⊤ ∧
      sourceMarkovStoppedShift S (sourceEmbeddedJumpIndex C n) x ω 0 = x :=
    sourceMarkovConditionedMeasure_finite_endpoint_ae S _ (sourceCtmcEmbeddedIndex_isStoppingTime S n) x
  have hident : (fun ω => (sourceEmbeddedExitIncrement C n ω, sourceEmbeddedExitState C n ω)) =ᵐ[μ]
      (fun ω => Prod.map (fun m : ℕ => m + 1) (id : E → E)
        ((sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω))).pred,
          sourceCtmcFirstExitDestination (sourceCtmcEmbeddedShift n x (S.trajectory ω)))) := by
    filter_upwards [hgood, hfinite] with ω hg hf
    cases hU : sourceEmbeddedJumpIndex C n ω with
    | top => exact (hf.1 hU).elim
    | coe u =>
      have hU' : sourceCtmcEmbeddedIndex (S.trajectory ω) n = (u : WithTop ℕ) := hU
      have hshift : sourceCtmcEmbeddedShift n x (S.trajectory ω) = fun i => S.trajectory ω (u+i) := by
        simp only [sourceCtmcEmbeddedShift]; rw [hU']; rfl
      rw [hshift] at hg ⊢
      have hV := sourceCtmc_actual_run_count (S.trajectory ω) n u hU' hg.2
      have hc := sourceCtmcFirstExitCount_pos hg.2
      simp only [Prod.map, id]
      unfold sourceEmbeddedExitIncrement sourceEmbeddedExitState sourceCtmcFirstExitDestination
        sourceEmbeddedJumpIndex
      rw [hV, hU']
      refine Prod.ext ?_ ?_
      · show (u + sourceCtmcFirstExitCount (fun i => S.trajectory ω (u+i))) - u =
          (sourceCtmcFirstExitCount (fun i => S.trajectory ω (u+i))).pred + 1
        rw [Nat.pred_eq_sub_one]; omega
      · rfl
  have hlaw := hsucc.congr hident
  have hind : IndepFun (sourceEmbeddedExitIncrement C n) (sourceEmbeddedExitState C n) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hlaw.aemeasurable.fst) (hlaw.aemeasurable.snd)]
    rw [hlaw.map_eq]
    have h1 : μ.map (sourceEmbeddedExitIncrement C n) =
        (geometricMeasure p).map (fun m : ℕ => m + 1) := by
      have := ((measurePreserving_fst (μ := (geometricMeasure p).map (fun m : ℕ => m + 1))
        (ν := sourceCtmcDiscreteExitMeasure K x)).hasLaw).fun_comp hlaw
      exact this.map_eq
    have h2 : μ.map (sourceEmbeddedExitState C n) = sourceCtmcDiscreteExitMeasure K x := by
      have := ((measurePreserving_snd (μ := (geometricMeasure p).map (fun m : ℕ => m + 1))
        (ν := sourceCtmcDiscreteExitMeasure K x)).hasLaw).fun_comp hlaw
      exact this.map_eq
    rw [h1, h2]
  refine ⟨hμ, hlaw, hind, ?_, rfl, ?_, fun y => ?_⟩
  · exact ((measurePreserving_fst (μ := (geometricMeasure p).map (fun m : ℕ => m + 1))
      (ν := sourceCtmcDiscreteExitMeasure K x)).hasLaw).fun_comp hlaw
  · exact ((measurePreserving_snd (μ := (geometricMeasure p).map (fun m : ℕ => m + 1))
      (ν := sourceCtmcDiscreteExitMeasure K x)).hasLaw).fun_comp hlaw
  · rw [sourceCtmcDiscreteExitMeasure_singleton]; rfl

/-! ### Exponential holding law and jump probabilities (lines 1719–1739) -/

/-- Lemma `mix-gam-negbin` in the form used at lines 1719–1721: the
`Geo_{ℕ*}(p)`-mixture of the laws `Gamma(m, λ)`, `m ≥ 1`, is `Exp(pλ)`. -/
theorem source_carac_L_proof_geometric_gamma_mixture (p : unitInterval) (rate : ℝ)
    (hrate : 0 < rate) :
    Measure.sum (fun (m : ℕ) => ENNReal.ofReal ((1 - p : ℝ) ^ m * p) •
      gammaMeasure ((m : ℝ) + 1) rate) = expMeasure ((p : ℝ) * rate) :=
  geometric_gamma_measure_mixture_eq_expMeasure p rate hrate

/-- Proof, lines 1722–1726: conditionally on `{X_{S_n} = x}` (with
`Q(x,x) ≠ 0`), `S_{n+1} − S_n ∼ Exp(λ(x)(1 − P(x,x))) = Exp(−Q(x,x))`. -/
theorem source_carac_L_proof_holding_law (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : C.generator x x ≠ 0) :
    HasLaw (sourceCtmcActualHoldingDuration C.chain C.waits n)
      (expMeasure (C.rate x * (1 - sourceGenKernelReal C x x))) (sourceGenConditioned C n x) ∧
    C.rate x * (1 - sourceGenKernelReal C x x) = -C.generator x x := by
  have hq : C.rate x * (1 - sourceGenKernelReal C x x) = -C.generator x x := by
    rw [source_gen_generator_entries]; simp; ring
  exact ⟨hq ▸ (source_carac_L_ii_b_laws C n x hpos hx).2.1, hq⟩

/-- Proof, lines 1727–1736: for `x` with `−Q(x,x) = λ(x)(1 − P(x,x)) > 0` and
`y ≠ x`: `P(X_{S_{n+1}} = y | X_{S_n} = x) = P(Z_{U_{n+1}} = y | Z_{U_n} = x)
= P(x,y)/(1 − P(x,x)) = λ(x)P(x,y)/(λ(x)(1 − P(x,x))) = −Q(x,y)/Q(x,x)`. -/
theorem source_carac_L_proof_jump_probability (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : 0 < -C.generator x x)
    (y : E) (hy : y ≠ x) :
    -C.generator x x = C.rate x * (1 - sourceGenKernelReal C x x) ∧
    sourceGenConditioned C n x {ω | sourceCtmcActualNextJumpState C.chain C.waits n ω = y} =
      sourceEmbeddedConditioned C n x {ω | sourceEmbeddedExitState C n ω = y} ∧
    sourceEmbeddedConditioned C n x {ω | sourceEmbeddedExitState C n ω = y} =
      ENNReal.ofReal (sourceGenKernelReal C x y / (1 - sourceGenKernelReal C x x)) ∧
    sourceGenKernelReal C x y / (1 - sourceGenKernelReal C x x) =
      C.rate x * sourceGenKernelReal C x y / (C.rate x * (1 - sourceGenKernelReal C x x)) ∧
    C.rate x * sourceGenKernelReal C x y / (C.rate x * (1 - sourceGenKernelReal C x x)) =
      -C.generator x y / C.generator x x := by
  have hgxx : C.generator x x = C.rate x * (sourceGenKernelReal C x x - 1) := by
    rw [source_gen_generator_entries]; simp
  have hgxy : C.generator x y = C.rate x * sourceGenKernelReal C x y := by
    rw [source_gen_generator_entries, ite_eq_left (Ne.symm hy)]
  have hr := C.rate_pos x
  have h1 : 0 < 1 - sourceGenKernelReal C x x := by
    rw [hgxx] at hx; nlinarith
  have hKlt : C.chain.transition x x < 1 := by
    have hle : C.chain.transition x x ≤ 1 := by
      rw [← C.chain.transition_row_sum x]; exact ENNReal.le_tsum x
    have hne : C.chain.transition x x ≠ 1 := by
      intro h; unfold sourceGenKernelReal at h1; rw [h] at h1; simp at h1
    exact lt_of_le_of_ne hle hne
  have hKfin : C.chain.transition x x ≠ ∞ := (hKlt.trans ENNReal.one_lt_top).ne
  have hKyfin : C.chain.transition x y ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((C.chain.transition_row_sum x) ▸ ENNReal.le_tsum y)
  have hposU : C.chain.measure (sourceMarkovEndpointEvent C.chain (sourceEmbeddedJumpIndex C n) x) ≠ 0 := by
    rwa [← measure_congr (sourceCtmcActualJumpEndpointEvent_ae_eq C.chain C.waits C.rate C.rate_pos
      C.wait_law C.nonexplosion n x)]
  obtain ⟨-, -, -, -, -, hstate, hrow⟩ := source_carac_L_proof_discrete_exit C n x hposU hKlt
  have hval : sourceEmbeddedConditioned C n x {ω | sourceEmbeddedExitState C n ω = y} =
      ENNReal.ofReal (sourceGenKernelReal C x y / (1 - sourceGenKernelReal C x x)) := by
    have := hstate.measure_eq (p := fun e => e = y) (measurableSet_singleton y)
    rw [this, Set.ofPred_eq_eq_singleton, hrow y, ite_eq_right hy]
    symm
    have h1' : 0 < 1 - (C.chain.transition x x).toReal := h1
    unfold sourceGenKernelReal
    rw [ENNReal.ofReal_div_of_pos h1', ENNReal.ofReal_toReal hKyfin,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ENNReal.ofReal_toReal hKfin]
  have hgen : C.rate x * sourceGenKernelReal C x y / (C.rate x * (1 - sourceGenKernelReal C x x)) =
      -C.generator x y / C.generator x x := by
    rw [hgxx, hgxy, neg_div, ← div_neg]; congr 1; ring
  have hgne : C.generator x x ≠ 0 := by intro h; rw [h] at hx; simp at hx
  refine ⟨by rw [hgxx]; ring, ?_, hval, (mul_div_mul_left _ _ hr.ne').symm, hgen⟩
  rw [hval, (source_carac_L_ii_b_laws C n x hpos hgne).2.2 y hy]
  congr 1
  rw [← hgen, mul_div_mul_left _ _ hr.ne']

/-- Proof, lines 1737–1739: if `Q(x,x) = 0` then `P(x,x) = 1`, `x` is
absorbing, and `S_{n+1} = ∞` on `{X_{S_n} = x}` (conditionally, almost surely). -/
theorem source_carac_L_proof_absorbing (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) (x : E)
    (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0) (hx : C.generator x x = 0) :
    C.chain.transition x x = 1 ∧
    ∀ᵐ ω ∂sourceGenConditioned C n x, sourceGenJumpTime C (n+1) ω = ∞ :=
  ⟨(sourceCtmcGenerator_diagonal_zero_iff C.rate C.rate_pos C.chain.transition
    C.chain.transition_row_sum x).mp hx, source_carac_L_ii_a C n x hpos hx⟩

/-- Proof, line 1719: `{Z_{U_n} = x} = {X_{S_n} = x}` (with `U_n < ∞`,
`S_n < ∞`), almost surely; hence the two conditionings coincide. -/
theorem source_carac_L_proof_conditioning_events (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ)
    (x : E) :
    sourceGenEndpointEvent C n x =ᵐ[C.chain.measure]
      sourceMarkovEndpointEvent C.chain (sourceEmbeddedJumpIndex C n) x ∧
    sourceGenConditioned C n x = sourceEmbeddedConditioned C n x :=
  ⟨sourceCtmcActualJumpEndpointEvent_ae_eq C.chain C.waits C.rate C.rate_pos C.wait_law
      C.nonexplosion n x,
    sourceCtmcActualJumpConditionedMeasure_eq_embedded C.chain C.waits C.rate C.rate_pos C.wait_law
      C.nonexplosion n x⟩

/-! ### Gamma law given the number of discrete steps (lines 1715–1718) -/

theorem sourceEmbeddedExitIncrement_measurable (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ) :
    Measurable (sourceEmbeddedExitIncrement C n) := by
  have h1 := sourceCtmcEmbeddedIndex_measurable C.chain (n+1)
  have h0 := sourceCtmcEmbeddedIndex_measurable C.chain n
  exact (measurable_of_countable (fun p : WithTop ℕ × WithTop ℕ => p.1.untopD 0 - p.2.untopD 0)).comp
    (h1.prodMk h0)

/-- Proof, lines 1715–1718: conditionally on `{X_{S_n} = x, U_{n+1} − U_n = m}`
(`m ≥ 1`, `P(x,x) < 1`), `S_{n+1} − S_n ∼ Exp(λ(x))^{*m} = Gamma(m, λ(x))`:
the restricted law is the mass of the conditioning event times `Gamma(m, λ(x))`;
and `Exp(λ)^{*m} = Gamma(m, λ)` (law of a sum of `m` i.i.d. `Exp(λ)`). -/
theorem source_carac_L_proof_gamma_conditional (C : SourceCtmcOriginalConstruction Ω E) (n : ℕ)
    (x : E) (hpos : C.chain.measure (sourceGenEndpointEvent C n x) ≠ 0)
    (hx : C.chain.transition x x < 1) (m : ℕ) (hm : 0 < m) :
    ((sourceGenConditioned C n x).restrict {ω | sourceEmbeddedExitIncrement C n ω = m}).map
        (sourceCtmcActualHoldingDuration C.chain C.waits n) =
      sourceGenConditioned C n x {ω | sourceEmbeddedExitIncrement C n ω = m} •
        gammaMeasure (m : ℝ) (C.rate x) ∧
    HasLaw (fun w : Fin m → ℝ => ∑ i, w i) (gammaMeasure (m : ℝ) (C.rate x))
      (Measure.pi (fun _ : Fin m => expMeasure (C.rate x))) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hcast : ((m' + 1 : ℕ) : ℝ) = (m' : ℝ) + 1 := by push_cast; ring
  refine ⟨?_, hcast ▸ sourceCtmc_finite_exp_sum_law (C.rate x) (C.rate_pos x) m'⟩
  let S := C.chain
  let K := S.transition
  let hK := S.transition_row_sum
  let _ := S.probability
  let _ := isProbabilityMeasure_expMeasure (C.rate_pos x)
  have hposU : S.measure (sourceMarkovEndpointEvent S (sourceEmbeddedJumpIndex C n) x) ≠ 0 := by
    rwa [← measure_congr (sourceCtmcActualJumpEndpointEvent_ae_eq S C.waits C.rate C.rate_pos
      C.wait_law C.nonexplosion n x)]
  have hceq : sourceGenConditioned C n x = sourceEmbeddedConditioned C n x :=
    sourceCtmcActualJumpConditionedMeasure_eq_embedded S C.waits C.rate C.rate_pos C.wait_law
      C.nonexplosion n x
  rw [hceq]
  let μ := sourceEmbeddedConditioned C n x
  let L := (canonicalSourceLawFrom K hK x).measure
  let W := Measure.infinitePi (fun _ : ℕ => expMeasure (C.rate x))
  let _ : IsProbabilityMeasure W := sourcePoissonWaitLaw_isProbability (C.rate x) (C.rate_pos x)
  let R : Ω → (ℕ → E) × (ℕ → ℝ) := fun ω =>
    (sourceCtmcEmbeddedShift n x (S.trajectory ω),
      fun i => C.waits (x, (sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω)
  have hrestart : HasLaw R (L.prod W) μ :=
    sourceCtmc_actual_embedded_restart_law S C.waits C.measurable_waits C.rate C.rate_pos C.wait_law
      C.independent_waits C.independent_chain_waits n x hposU
  let G : (ℕ → E) × (ℕ → ℝ) → ℕ × ℝ := fun q =>
    ((sourceCtmcFirstExitCount q.1).pred + 1,
      sourcePoissonArrival q.2 ((sourceCtmcFirstExitCount q.1).pred + 1))
  have hGm : Measurable G := by
    have hc : Measurable (fun q : (ℕ → E) × (ℕ → ℝ) => (sourceCtmcFirstExitCount q.1).pred + 1) :=
      (measurable_of_countable (fun k : ℕ => k.pred + 1)).comp
        (sourceCtmcFirstExitCount_measurable.comp measurable_fst)
    have hH : Measurable (fun p : (ℕ → ℝ) × ℕ => sourcePoissonArrival p.1 p.2) :=
      measurable_from_prod_countable_left (fun k => measurable_sourcePoissonArrival k)
    exact hc.prodMk (hH.comp (measurable_snd.prodMk hc))
  -- a.e. identification of (U_{n+1}-U_n, S_{n+1}-S_n) with G ∘ R
  have hgoodmeas : Measurable (fun z : ℕ → E => z 0 = x ∧ sourceCtmcFirstExitIndex z ≠ ⊤) := by
    apply measurableSet_setOfPred.mp
    exact ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
      (((measurableSet_singleton (⊤ : WithTop ℕ)).preimage sourceCtmcFirstExitIndex_measurable).compl)
  have hfst : HasLaw (fun ω => (R ω).1) L μ := (measurePreserving_fst.hasLaw).fun_comp hrestart
  have hgood : ∀ᵐ ω ∂μ, (R ω).1 0 = x ∧ sourceCtmcFirstExitIndex (R ω).1 ≠ ⊤ :=
    (hfst.ae_iff hgoodmeas).mpr (sourceCtmc_canonical_exit_good_ae K hK x hx)
  have hfinite : ∀ᵐ ω ∂μ, sourceEmbeddedJumpIndex C n ω ≠ ⊤ ∧
      sourceMarkovStoppedShift S (sourceEmbeddedJumpIndex C n) x ω 0 = x :=
    sourceMarkovConditionedMeasure_finite_endpoint_ae S _ (sourceCtmcEmbeddedIndex_isStoppingTime S n) x
  have hclock : ∀ᵐ ω ∂μ,
      (∀ k, 0 < sourceCtmcWait (fun k ω => S.trajectory ω k) C.waits k ω) ∧
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) C.waits) ω = ∞ :=
    Filter.Eventually.filter_mono (sourceCtmc_endpoint_conditioning_absolutelyContinuous S n x).ae_le
      ((sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) C.waits C.rate
        C.rate_pos C.wait_law).and C.nonexplosion)
  have hident : (fun ω => (sourceEmbeddedExitIncrement C n ω,
      sourceCtmcActualHoldingDuration S C.waits n ω)) =ᵐ[μ] fun ω => G (R ω) := by
    filter_upwards [hgood, hfinite, hclock] with ω hg hf hc
    cases hU : sourceEmbeddedJumpIndex C n ω with
    | top => exact (hf.1 hU).elim
    | coe u =>
      have hU' : sourceCtmcEmbeddedIndex (S.trajectory ω) n = (u : WithTop ℕ) := hU
      have hshift : (R ω).1 = fun i => S.trajectory ω (u+i) := by
        simp only [R, sourceCtmcEmbeddedShift]; rw [hU']; rfl
      have hx' : S.trajectory ω u = x := by simpa only [hshift, Nat.add_zero] using hg.1
      have he : sourceCtmcFirstExitIndex (fun i => S.trajectory ω (u+i)) ≠ ⊤ := by
        rw [← hshift]; exact hg.2
      have hu := sourceCtmc_arrivals_unbounded (fun k ω => S.trajectory ω k) C.waits ω hc.1 hc.2
      have hid := sourceCtmc_actual_holding_exit_identity (S.trajectory ω) (fun q => C.waits q ω)
        hc.1 hu n u hU' he
      have hrow : (R ω).2 = fun i => C.waits (S.trajectory ω u, u+i) ω := by
        change (fun i => C.waits (x, (sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω) = _
        rw [hU', hx']; rfl
      have hV := sourceCtmc_actual_run_count (S.trajectory ω) n u hU' he
      have hcnt := sourceCtmcFirstExitCount_pos he
      refine Prod.ext ?_ ?_
      · show (sourceCtmcEmbeddedIndex (S.trajectory ω) (n+1)).untopD 0 -
            (sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 = (G (R ω)).1
        rw [hV, hU']
        show (u + sourceCtmcFirstExitCount (fun i => S.trajectory ω (u+i))) - u =
          (sourceCtmcFirstExitCount (R ω).1).pred + 1
        rw [hshift, Nat.pred_eq_sub_one]; omega
      · have h2 := congrArg Prod.fst hid.2
        change sourceCtmcActualHoldingDuration S C.waits n ω = _ at h2
        rw [h2, ← hshift, ← hrow]
        rfl
  have hpair : HasLaw (fun ω => (sourceEmbeddedExitIncrement C n ω,
      sourceCtmcActualHoldingDuration S C.waits n ω)) ((L.prod W).map G) μ :=
    (show HasLaw G ((L.prod W).map G) (L.prod W) from ⟨hGm.aemeasurable, rfl⟩).fun_comp hrestart
      |>.congr hident
  have hBm : MeasurableSet {ω | sourceEmbeddedExitIncrement C n ω = m' + 1} :=
    (sourceEmbeddedExitIncrement_measurable C n) (measurableSet_singleton _)
  have hholdae : AEMeasurable (sourceCtmcActualHoldingDuration S C.waits n) μ :=
    hpair.aemeasurable.snd
  have hcount : MeasurableSet {z : ℕ → E | (sourceCtmcFirstExitCount z).pred + 1 = m' + 1} :=
    ((measurable_of_countable (fun k : ℕ => k.pred + 1)).comp sourceCtmcFirstExitCount_measurable)
      (measurableSet_singleton _)
  have hgamma : W.map (fun w => sourcePoissonArrival w (m' + 1)) = gammaMeasure ((m' : ℝ) + 1) (C.rate x) :=
    (hasLaw_partialSum_exp_iid W (fun i w => w i) (C.rate x) (C.rate_pos x)
      (sourcePoissonWaitLaw_independent (C.rate x) (C.rate_pos x))
      (sourcePoissonWaitLaw_coordinate_law (C.rate x) (C.rate_pos x)) m').map_eq
  have key : ∀ A : Set ℝ, MeasurableSet A →
      μ ({ω | sourceEmbeddedExitIncrement C n ω = m' + 1} ∩
        sourceCtmcActualHoldingDuration S C.waits n ⁻¹' A) =
      L {z | (sourceCtmcFirstExitCount z).pred + 1 = m' + 1} * gammaMeasure ((m' : ℝ) + 1) (C.rate x) A := by
    intro A hA
    have hset : {ω | sourceEmbeddedExitIncrement C n ω = m' + 1} ∩
        sourceCtmcActualHoldingDuration S C.waits n ⁻¹' A =
        (fun ω => (sourceEmbeddedExitIncrement C n ω, sourceCtmcActualHoldingDuration S C.waits n ω)) ⁻¹'
          ({m' + 1} ×ˢ A) := by
      ext ω; simp [and_comm]
    rw [hset, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable
      ((measurableSet_singleton _).prod hA), hpair.map_eq, Measure.map_apply hGm
      ((measurableSet_singleton _).prod hA)]
    have hG : G ⁻¹' ({m' + 1} ×ˢ A) =
        {z : ℕ → E | (sourceCtmcFirstExitCount z).pred + 1 = m' + 1} ×ˢ
          ((fun w => sourcePoissonArrival w (m' + 1)) ⁻¹' A) := by
      ext q
      simp only [G, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h1.symm ▸ h2⟩
    rw [hG, Measure.prod_prod, ← Measure.map_apply (measurable_sourcePoissonArrival _) hA, hgamma]
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hholdae.restrict hA, Measure.restrict_apply' hBm,
    Set.inter_comm, key A hA, Measure.smul_apply, smul_eq_mul]
  have hBmass : μ {ω | sourceEmbeddedExitIncrement C n ω = m' + 1} =
      L {z | (sourceCtmcFirstExitCount z).pred + 1 = m' + 1} := by
    have := key Set.univ MeasurableSet.univ
    have _ : IsProbabilityMeasure (gammaMeasure ((m' : ℝ) + 1) (C.rate x)) :=
      isProbabilityMeasure_gammaMeasure (by positivity) (C.rate_pos x)
    rw [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this
    exact this
  rw [hBmass, hcast]

end ProSto.Poisson
