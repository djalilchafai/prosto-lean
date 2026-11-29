import ProSto.Poisson.SourcePoissonizedChain
import ProSto.Poisson.CtmcActualHoldingExitConditional

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

/-! ch-poisson.tex 1360–1367 (example `pcm`, poissonization of a discrete-time
Markov chain): the jump mechanism `P` intervenes at the arrival times of the
independent `PPS(0,λ)`, whose spacings `T_{n+1}-T_n` are i.i.d. `Exp(λ)`; `P`
causes a jump only after a geometric number of trials; hence, given the
position, the inter-jump times of `t ↦ Z_{N_t}` are geometric sums of
independent exponentials, and they are exponential `Exp(λ(1-P(x,x)))`.

The independence of `Z` and `N` (as processes) is transferred to the waiting
sequence of `N` (`pps_waits_indepFun`: the waits are measurable functions of the
counting path, read at rational times). The strong Markov restart at the
`n`-th actual jump index of `Z` jointly with the shifted waits
(`poissonized_restart_law`) and the accepted pathwise identification of the
jump times of `t ↦ Z_{N_t}` with the arrival times at the change indices of `Z`
give the result via the accepted geometric/exponential calculation
`sourceCtmcCanonicalHoldingExit_law`. -/

/-! ### Recovering the waits of a PPS from its counting path -/

/-- `T_i` read from a counting path: the infimum of the nonnegative rationals `q` with `i ≤ f q`. -/
def ppsArrivalOf (f : ℝ → ℕ) (i : ℕ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if (0 : ℝ) ≤ q ∧ i ≤ f q then ENNReal.ofReal q else ⊤

theorem ppsArrivalOf_measurable (i : ℕ) : Measurable (fun f : ℝ → ℕ => ppsArrivalOf f i) := by
  refine Measurable.iInf fun q => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hq : (0 : ℝ) ≤ q
  · simp only [hq, true_and]
    exact (measurable_pi_apply (q : ℝ)) measurableSet_Ici
  · simp [hq]

theorem ppsArrivalOf_eq (w : ℕ → ℝ) (hp : ∀ k, 0 < w k)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (f : ℝ → ℕ)
    (hf : ∀ t, 0 ≤ t → f t = sourcePoissonCount w t) (i : ℕ) :
    ppsArrivalOf f i = ENNReal.ofReal (sourcePoissonArrival w i) := by
  have ha0 := sourceCtmcArrival_nonneg w hp i
  have key : ∀ q : ℚ, (0 : ℝ) ≤ q → (i ≤ f q ↔ sourcePoissonArrival w i ≤ q) := fun q hq => by
    rw [hf q hq]; exact (sourceCtmcCount_threshold w hp hu i ⟨q, hq⟩).symm
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hc
    have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
    have haq : sourcePoissonArrival w i < q := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hq0'] at hq1
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).mp hq1
    refine (iInf_le _ q).trans ?_
    rw [if_pos ⟨hq0', (key q hq0').mpr haq.le⟩]
    refine le_of_lt ?_
    rw [ENNReal.ofReal]
    exact hq2
  · refine le_iInf fun q => ?_
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal ((key q h.1).mp h.2)
    · exact le_top

/-- The `i`-th wait read from a counting path. -/
def ppsWaitOf (f : ℝ → ℕ) (i : ℕ) : ℝ := (ppsArrivalOf f (i + 1) - ppsArrivalOf f i).toReal

theorem ppsWaitOf_measurable (i : ℕ) : Measurable (fun f : ℝ → ℕ => ppsWaitOf f i) :=
  ((ppsArrivalOf_measurable (i + 1)).sub (ppsArrivalOf_measurable i)).ennreal_toReal

theorem ppsWaitOf_eq (w : ℕ → ℝ) (hp : ∀ k, 0 < w k)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (f : ℝ → ℕ)
    (hf : ∀ t, 0 ≤ t → f t = sourcePoissonCount w t) (i : ℕ) : ppsWaitOf f i = w i := by
  unfold ppsWaitOf
  rw [ppsArrivalOf_eq w hp hu f hf, ppsArrivalOf_eq w hp hu f hf,
    ← ENNReal.ofReal_sub _ (sourceCtmcArrival_nonneg w hp i)]
  have : sourcePoissonArrival w (i + 1) - sourcePoissonArrival w i = w i := by
    simp [sourcePoissonArrival, Finset.sum_range_succ]
  rw [this, ENNReal.toReal_ofReal (hp i).le]

/-- «`N` indépendant de `Z`» transfers to the waiting sequence of the PPS. -/
theorem pps_waits_indepFun {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (N : Ω → ℝ → ℕ) (W : ℕ → Ω → ℝ)
    (rate : ℝ) (hr : 0 < rate) (hWl : ∀ i, HasLaw (W i) (expMeasure rate) P) (hWi : iIndepFun W P)
    (hNW : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t)
    (hind : IndepFun Y N P) : IndepFun Y (fun ω i => W i ω) P := by
  have h1 : IndepFun Y (fun ω => fun i => ppsWaitOf (N ω) i) P :=
    hind.comp (φ := id) (ψ := fun f i => ppsWaitOf f i) measurable_id
      (measurable_pi_iff.mpr ppsWaitOf_measurable)
  refine h1.congr (EventuallyEq.refl _ _) ?_
  filter_upwards [hNW, sourcePoisson_clock_good_ae P W rate hr hWl hWi] with ω hω hg
  funext i
  exact ppsWaitOf_eq _ hg.1 hg.2 _ hω i

/-! ### Strong Markov restart with the single waiting sequence -/

section Restart
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

theorem poissonized_restart_law (S : SourceMarkovProcess Ω E) (W : ℕ → Ω → ℝ)
    (hW : ∀ i, Measurable (W i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (W i) (expMeasure rate) S.measure) (hi : iIndepFun W S.measure)
    (hZW : IndepFun S.trajectory (fun ω i => W i ω) S.measure) (n : ℕ) (x : E)
    (hpos : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0) :
    HasLaw (fun ω => (sourceCtmcEmbeddedShift n x (S.trajectory ω),
      fun i => W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω))
      (((canonicalSourceLawFrom S.transition S.transition_row_sum x).measure).prod
        (Measure.infinitePi (fun _ : ℕ => expMeasure rate)))
      (sourceMarkovConditionedMeasure S
        (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) := by
  letI := S.probability
  letI := isProbabilityMeasure_expMeasure hr
  let A : Unit × ℕ → Ω → ℝ := fun q => W q.2
  let rA : Unit → ℝ := fun _ => rate
  have hA : ∀ q, Measurable (A q) := fun q => hW q.2
  have hlawA : ∀ q, HasLaw (A q) (expMeasure (rA q.1)) S.measure := fun q => hlaw q.2
  have hinj : Function.Injective (fun q : Unit × ℕ => q.2) :=
    fun a b h => Prod.ext (Subsingleton.elim _ _) h
  have hiA : iIndepFun A S.measure := hi.precomp hinj
  have hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure :=
    hZW.comp (φ := id) (ψ := fun (v : ℕ → ℝ) (q : Unit × ℕ) => v q.2) measurable_id
      (measurable_pi_iff.mpr fun q => measurable_pi_apply q.2)
  let T : Ω → WithTop ℕ := fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n
  let H := sourceMarkovEndpointEvent S T x
  have hH : H = S.trajectory ⁻¹' sourceCtmcEmbeddedEndpointSet n x := by
    ext ω
    simp [H, sourceMarkovEndpointEvent, generalPathStoppedAtEndpoint,
      generalPathFiniteStoppedEndpoint, sourceCtmcEmbeddedEndpointSet, T]
  have hN := (sourceCtmcEmbeddedIndex_path_measurable (E := E) n).untopD 0
  have hB := sourceCtmc_random_row_shift_measurable S.trajectory S.measurable_trajectory
    (fun z => (sourceCtmcEmbeddedIndex z n).untopD 0) hN A hA ()
  have hF := sourceCtmcEmbeddedShift_measurable (E := E) n x
  have hpair : Measurable (fun ω => (sourceCtmcEmbeddedShift n x (S.trajectory ω),
      fun i => W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω)) :=
    (hF.comp S.measurable_trajectory).prodMk hB
  have hraw := sourceCtmc_random_row_shift_restricted_joint S.measure S.trajectory
    S.measurable_trajectory (fun z => (sourceCtmcEmbeddedIndex z n).untopD 0) hN A hA rA hlawA
    hiA hZA () hr (sourceCtmcEmbeddedEndpointSet n x) (sourceCtmcEmbeddedEndpointSet_measurable n x)
    (sourceCtmcEmbeddedShift n x) hF
  rw [← hH] at hraw
  have hshift : sourceCtmcEmbeddedShift n x ∘ S.trajectory = sourceMarkovStoppedShift S T x := by
    funext ω i
    unfold sourceCtmcEmbeddedShift sourceMarkovStoppedShift generalPathRandomTimeShift
    change (match sourceCtmcEmbeddedIndex (S.trajectory ω) n with
      | ⊤ => fun _ => x
      | (u : ℕ) => fun j => S.trajectory ω (u+j)) i = _
    dsimp only [T]
    cases sourceCtmcEmbeddedIndex (S.trajectory ω) n <;> rfl
  have hnorm := sourceMarkovConditionedMeasure_shift_law S T
    (sourceCtmcEmbeddedIndex_isStoppingTime S n) x hpos
  refine ⟨hpair.aemeasurable, ?_⟩
  change Measure.map _ ((S.measure H)⁻¹ • S.measure.restrict H) = _
  rw [Measure.map_smul _ hpair.aemeasurable]
  erw [hraw]
  rw [← Measure.prod_smul_left]
  rw [← Measure.map_smul _ (hF.comp S.measurable_trajectory).aemeasurable]
  change (Measure.map (sourceCtmcEmbeddedShift n x ∘ S.trajectory)
    (sourceMarkovConditionedMeasure S T x)).prod _ = _
  rw [hshift, hnorm]

end Restart

/-! ### Holding times of the poissonized chain -/

section Holding
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The poissonized chain `t ↦ Z_{N_t}`. -/
def sourcePoissonizedPath (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ) (ω : Ω) (t : ℝ≥0) : E :=
  S.trajectory ω (N ω t)

theorem poissonized_path_eq_clock (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ)
    (W : ℕ → Ω → ℝ) (ω : Ω) (hN : ∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t) :
    sourcePoissonizedPath S N ω = sourceCtmcClockPath (S.trajectory ω) (fun k => W k ω) := by
  funext t
  simp only [sourcePoissonizedPath, sourceCtmcClockPath, hN t t.2]

/-- Holding time after the `n`-th jump of the poissonized chain, given the
position `x` at that jump (with `P(x,x) < 1`): it is a geometric sum of the
i.i.d. exponential waits, and it is exponential `Exp(λ(1-P(x,x)))`, jointly with
the exit state. -/
theorem poissonized_holding_exit (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ)
    (W : ℕ → Ω → ℝ) (hW : ∀ i, Measurable (W i)) (rate : ℝ) (hr : 0 < rate)
    (hWl : ∀ i, HasLaw (W i) (expMeasure rate) S.measure) (hWi : iIndepFun W S.measure)
    (hNW : ∀ᵐ ω ∂S.measure, ∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t)
    (hind : IndepFun S.trajectory N S.measure) (n : ℕ) (x : E) (hx : S.transition x x < 1)
    (hpos : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0) :
    (∀ᵐ ω ∂sourceMarkovConditionedMeasure S
        (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x,
      sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) (n+1) ≠ ∞ ∧
      0 < sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω)) ∧
      (sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n).1 =
        ∑ i ∈ Finset.range (sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω))),
          W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω) ∧
    HasLaw (fun ω => ((sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω))).pred,
        fun i => W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω))
      ((geometricMeasure (sourceCtmcExitSuccess S.transition S.transition_row_sum x)).prod
        (Measure.infinitePi (fun _ : ℕ => expMeasure rate)))
      (sourceMarkovConditionedMeasure S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ∧
    HasLaw (fun ω => sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n)
      ((expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ) * rate)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x))
      (sourceMarkovConditionedMeasure S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) := by
  letI := S.probability
  letI := isProbabilityMeasure_expMeasure hr
  have hZW := pps_waits_indepFun S.measure S.trajectory N W rate hr hWl hWi hNW hind
  let T : Ω → WithTop ℕ := fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n
  let μ := sourceMarkovConditionedMeasure S T x
  let L := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
  let Wl := Measure.infinitePi (fun _ : ℕ => expMeasure rate)
  let R : Ω → (ℕ → E) × (ℕ → ℝ) := fun ω =>
    (sourceCtmcEmbeddedShift n x (S.trajectory ω), fun i => W ((T ω).untopD 0 + i) ω)
  have hrestart : HasLaw R (L.prod Wl) μ :=
    poissonized_restart_law S W hW rate hr hWl hWi hZW n x hpos
  have hcanonical : HasLaw sourceCtmcCanonicalHoldingExit
      ((expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ) * rate)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x)) (L.prod Wl) :=
    sourceCtmcCanonicalHoldingExit_law S.transition S.transition_row_sum x hx rate hr
  have hgoodmeas : Measurable (fun z : ℕ → E => z 0 = x ∧ sourceCtmcFirstExitIndex z ≠ ⊤) := by
    apply measurableSet_setOfPred.mp
    exact ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
      (((measurableSet_singleton (⊤ : WithTop ℕ)).preimage sourceCtmcFirstExitIndex_measurable).compl)
  have hfst : HasLaw (Prod.fst : (ℕ → E) × (ℕ → ℝ) → (ℕ → E)) L (L.prod Wl) :=
    measurePreserving_fst.hasLaw
  have hgoodpair : ∀ᵐ q ∂L.prod Wl, q.1 0 = x ∧ sourceCtmcFirstExitIndex q.1 ≠ ⊤ :=
    (hfst.ae_iff hgoodmeas).mpr (sourceCtmc_canonical_exit_good_ae S.transition S.transition_row_sum x hx)
  have hgood : ∀ᵐ ω ∂μ, (R ω).1 0 = x ∧ sourceCtmcFirstExitIndex (R ω).1 ≠ ⊤ :=
    (hrestart.ae_iff (hgoodmeas.comp measurable_fst)).mpr hgoodpair
  have hfinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤ ∧ sourceMarkovStoppedShift S T x ω 0 = x :=
    sourceMarkovConditionedMeasure_finite_endpoint_ae S T (sourceCtmcEmbeddedIndex_isStoppingTime S n) x
  have hclock : ∀ᵐ ω ∂μ, ((∀ i, 0 < W i ω) ∧ (∀ b : ℝ, ∃ k, b < sourcePoissonArrival (fun i => W i ω) k)) ∧
      (∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t) :=
    Filter.Eventually.filter_mono (sourceCtmc_endpoint_conditioning_absolutelyContinuous S n x).ae_le
      ((sourcePoisson_clock_good_ae S.measure W rate hr hWl hWi).and hNW)
  have hidentity : ∀ᵐ ω ∂μ,
      sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) (n+1) ≠ ∞ ∧
      0 < sourceCtmcFirstExitCount (R ω).1 ∧
      sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n = sourceCtmcCanonicalHoldingExit (R ω) := by
    filter_upwards [hgood, hfinite, hclock] with ω hg hf hc
    rw [poissonized_path_eq_clock S N W ω hc.2]
    cases hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n with
    | top => exact (hf.1 hU).elim
    | coe u =>
      have hshift : (R ω).1 = fun i => S.trajectory ω (u+i) := by
        simp [R, T, sourceCtmcEmbeddedShift, hU]
      have he : sourceCtmcFirstExitIndex (fun i => S.trajectory ω (u+i)) ≠ ⊤ := by
        rw [← hshift]; exact hg.2
      have hid := sourceCtmc_actual_holding_exit_identity (S.trajectory ω) (fun q => W q.2 ω)
        hc.1.1 hc.1.2 n u hU he
      refine ⟨hid.1, sourceCtmcFirstExitCount_pos hg.2, hid.2.trans ?_⟩
      have hrow : (R ω).2 = fun i => W (u+i) ω := by
        simp only [R, T, hU]; rfl
      rw [← hshift, ← hrow]
  refine ⟨?_, ?_, (hcanonical.fun_comp hrestart).congr (hidentity.mono (fun _ h => h.2.2))⟩
  · filter_upwards [hidentity] with ω h
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]
    simp only [sourceCtmcCanonicalHoldingExit, sourcePoissonArrival]
    rw [← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h.2.1]
  · have hR := sourceCtmcDiscreteExitMeasure_probability S.transition S.transition_row_sum x hx
    have hB := sourceCtmc_actual_exit_pair_law S.transition S.transition_row_sum x hx
    have hBm : MeasurePreserving (fun z : ℕ → E =>
        ((sourceCtmcFirstExitCount z).pred, sourceCtmcFirstExitDestination z)) L
        ((geometricMeasure (sourceCtmcExitSuccess S.transition S.transition_row_sum x)).prod
          (sourceCtmcDiscreteExitMeasure S.transition x)) :=
      ⟨((measurable_of_countable Nat.pred).comp sourceCtmcFirstExitCount_measurable).prodMk
        sourceCtmcFirstExitDestination_measurable, hB.map_eq⟩
    have hG := measurePreserving_fst.comp hBm
    have hid : MeasurePreserving (id : (ℕ → ℝ) → (ℕ → ℝ)) Wl Wl := ⟨measurable_id, Measure.map_id⟩
    haveI : IsProbabilityMeasure Wl := sourcePoissonWaitLaw_isProbability rate hr
    haveI : IsProbabilityMeasure L := (canonicalSourceLawFrom S.transition S.transition_row_sum x).probability
    have hcomp := (hG.prod hid).hasLaw.fun_comp hrestart
    exact hcomp

/-- The event `{S_n < ∞, X_{S_n} = x}` for the poissonized path. -/
def sourcePoissonizedJumpEvent (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ) (n : ℕ) (x : E) :
    Set Ω :=
  {ω | sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) n ≠ ∞ ∧
    sourcePoissonizedPath S N ω (sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) n).toNNReal = x}

theorem poissonized_jumpEvent_ae_eq (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ)
    (W : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hWl : ∀ i, HasLaw (W i) (expMeasure rate) S.measure) (hWi : iIndepFun W S.measure)
    (hNW : ∀ᵐ ω ∂S.measure, ∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t)
    (n : ℕ) (x : E) :
    sourcePoissonizedJumpEvent S N n x =ᵐ[S.measure]
      sourceMarkovEndpointEvent S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x := by
  letI := S.probability
  have hH : sourceMarkovEndpointEvent S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x =
      S.trajectory ⁻¹' sourceCtmcEmbeddedEndpointSet n x := by
    ext ω
    simp [generalPathStoppedAtEndpoint, generalPathFiniteStoppedEndpoint,
      sourceCtmcEmbeddedEndpointSet]
  rw [hH, eventuallyEq_set]
  filter_upwards [sourcePoisson_clock_good_ae S.measure W rate hr hWl hWi, hNW] with ω hg hN
  have hpath := poissonized_path_eq_clock S N W ω hN
  have hJ := sourceCtmcContinuousJumpTimes_eq_embedded (S.trajectory ω) (fun k => W k ω) hg.1 hg.2
  simp only [sourcePoissonizedJumpEvent, mem_setOf_eq, hpath, hJ, mem_preimage,
    sourceCtmcEmbeddedEndpointSet, mem_iUnion]
  unfold sourceCtmcEmbeddedClock
  cases hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n with
  | top => simp [sourceCtmcClockAt]
  | coe u =>
    erw [sourceCtmcClockAt_eq_arrivalNN _ hg.1]
    rw [ENNReal.toNNReal_coe,
      sourceCtmcClockPath_at_arrival _ _ hg.1 hg.2]
    constructor
    · rintro ⟨-, h⟩; exact ⟨u, rfl, h⟩
    · rintro ⟨v, hv, h⟩
      have : v = u := WithTop.coe_injective hv.symm
      subst this
      exact ⟨ENNReal.coe_ne_top, h⟩

/-- ch-poisson.tex 1360–1367 (example `pcm`): for a Markov chain `Z` with kernel
`P` and an independent `PPS(0,λ)` `N` with i.i.d. `Exp(λ)` waits
`(W_n) = (T_{n+1}-T_n)`, consider the poissonized chain `X_t = Z_{N_t}` and its
jump times `S_n` (strict-future infima, `S_0 = 0`). Given the position
`X_{S_n} = x` (conditioning on `{S_n < ∞, X_{S_n} = x}` of positive
probability) with `P(x,x) < 1`: almost surely `S_{n+1} < ∞` and the
inter-jump time `S_{n+1}-S_n` is the geometric sum `W_{J}+⋯+W_{J+G-1}` where
`G ≥ 1` is the number of trials of `P` needed to leave `x`; `G-1` is
geometric `Geo(1-P(x,x))` and independent of the i.i.d. `Exp(λ)` sequence
`(W_{J+i})_i`; and `S_{n+1}-S_n ∼ Exp(λ(1-P(x,x)))`, jointly with the exit
state, whose law is `P(x,·)` restricted off `x` and normalized. -/
theorem source_poissonized_holding_times (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ)
    (W : ℕ → Ω → ℝ) (hW : ∀ i, Measurable (W i)) (rate : ℝ) (hr : 0 < rate)
    (hWl : ∀ i, HasLaw (W i) (expMeasure rate) S.measure) (hWi : iIndepFun W S.measure)
    (hNW : ∀ᵐ ω ∂S.measure, ∀ t, 0 ≤ t → N ω t = sourcePoissonCount (fun i => W i ω) t)
    (hind : IndepFun S.trajectory N S.measure) (n : ℕ) (x : E) (hx : S.transition x x < 1)
    (hpos : S.measure (sourcePoissonizedJumpEvent S N n x) ≠ 0) :
    ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ) =
      1 - (S.transition x x).toReal) ∧
    (∀ᵐ ω ∂S.measure[|sourcePoissonizedJumpEvent S N n x],
      sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) (n+1) ≠ ∞ ∧
      0 < sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω)) ∧
      (sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n).1 =
        ∑ i ∈ Finset.range (sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω))),
          W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω) ∧
    HasLaw (fun ω => ((sourceCtmcFirstExitCount (sourceCtmcEmbeddedShift n x (S.trajectory ω))).pred,
        fun i => W ((sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0 + i) ω))
      ((geometricMeasure (sourceCtmcExitSuccess S.transition S.transition_row_sum x)).prod
        (Measure.infinitePi (fun _ : ℕ => expMeasure rate)))
      (S.measure[|sourcePoissonizedJumpEvent S N n x]) ∧
    HasLaw (fun ω => sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n)
      ((expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ) * rate)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x))
      (S.measure[|sourcePoissonizedJumpEvent S N n x]) ∧
    HasLaw (fun ω => (sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n).1)
      (expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ) * rate))
      (S.measure[|sourcePoissonizedJumpEvent S N n x]) := by
  letI := S.probability
  have hae := poissonized_jumpEvent_ae_eq S N W rate hr hWl hWi hNW n x
  have hcond : S.measure[|sourcePoissonizedJumpEvent S N n x] =
      sourceMarkovConditionedMeasure S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x := by
    rw [ProbabilityTheory.cond, Measure.restrict_congr_set hae, measure_congr hae]
    rfl
  have hpos' := (measure_congr hae) ▸ hpos
  obtain ⟨h1, h2, h3⟩ := poissonized_holding_exit S N W hW rate hr hWl hWi hNW hind n x hx hpos'
  rw [hcond]
  refine ⟨rfl, h1, h2, h3, ?_⟩
  haveI := sourceCtmcDiscreteExitMeasure_probability S.transition S.transition_row_sum x hx
  exact (measurePreserving_fst.hasLaw).fun_comp h3

/-- Same conclusion stated with the project's literal `PPS(0,λ)` hypothesis
`PpsSourceCounting` (no named waiting sequence): given `X_{S_n} = x` with
`P(x,x) < 1`, `S_{n+1}-S_n ∼ Exp(λ(1-P(x,x)))`, jointly with the exit state. -/
theorem source_poissonized_holding_exponential (S : SourceMarkovProcess Ω E) (N : Ω → ℝ → ℕ)
    (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting S.measure N rate)
    (hind : IndepFun S.trajectory N S.measure) (n : ℕ) (x : E) (hx : S.transition x x < 1)
    (hpos : S.measure (sourcePoissonizedJumpEvent S N n x) ≠ 0) :
    (∀ᵐ ω ∂S.measure[|sourcePoissonizedJumpEvent S N n x],
      sourceCtmcContinuousJumpTimes (sourcePoissonizedPath S N ω) (n+1) ≠ ∞) ∧
    HasLaw (fun ω => sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n)
      ((expMeasure ((1 - (S.transition x x).toReal) * rate)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x))
      (S.measure[|sourcePoissonizedJumpEvent S N n x]) ∧
    HasLaw (fun ω => (sourceCtmcPathHoldingExit (sourcePoissonizedPath S N ω) n).1)
      (expMeasure ((1 - (S.transition x x).toReal) * rate))
      (S.measure[|sourcePoissonizedJumpEvent S N n x]) := by
  obtain ⟨W, hW, hWl, hWi, hNW⟩ := hN
  obtain ⟨he, h1, -, h3, h4⟩ :=
    source_poissonized_holding_times S N W hW rate hr hWl hWi hNW hind n x hx hpos
  rw [he] at h3 h4
  exact ⟨h1.mono fun _ h => h.1, h3, h4⟩

end Holding

end ProSto.Poisson
