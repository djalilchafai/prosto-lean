import ProSto.Poisson.CtmcActualHoldingExitIdentity

/-! The nonabsorbing clause on the actual process, under finite-U_n endpoint
conditioning. Subsequent source assembly identifies this event with the
printed {S_n<infinity,X_(S_n)=x} event. -/
open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

theorem sourceCtmc_endpoint_conditioning_absolutelyContinuous (S : SourceMarkovProcess Ω E)
    (n : ℕ) (x : E) :
    sourceMarkovConditionedMeasure S (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x ≪ S.measure :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

theorem sourceCtmc_actual_holding_exit_conditional (S : SourceMarkovProcess Ω E)
    (A : E × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : E → ℝ)
    (hr : ∀ x, 0 < rate x)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) S.measure)
    (hi : iIndepFun A S.measure)
    (hZA : IndepFun S.trajectory (fun ω q => A q ω) S.measure)
    (hnonexplosion : ∀ᵐ ω ∂S.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞)
    (n : ℕ) (x : E) (hx : S.transition x x < 1)
    (hpos : S.measure (sourceMarkovEndpointEvent S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) ≠ 0) :
    (∀ᵐ ω ∂sourceMarkovConditionedMeasure S
      (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x,
      sourceCtmcActualJumpTime S A (n+1) ω ≠ ∞) ∧
    HasLaw (fun ω => sourceCtmcPathHoldingExit (sourceCtmcActualPath S A ω) n)
      ((expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ)*rate x)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x))
      (sourceMarkovConditionedMeasure S
        (fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n) x) := by
  letI := S.probability
  letI := isProbabilityMeasure_expMeasure (hr x)
  let T : Ω → WithTop ℕ := fun ω => sourceCtmcEmbeddedIndex (S.trajectory ω) n
  let μ := sourceMarkovConditionedMeasure S T x
  let L := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
  let W := Measure.infinitePi (fun _ : ℕ => expMeasure (rate x))
  let R : Ω → (ℕ → E) × (ℕ → ℝ) := fun ω =>
    (sourceCtmcEmbeddedShift n x (S.trajectory ω), fun i => A (x,(T ω).untopD 0+i) ω)
  have hrestart : HasLaw R (L.prod W) μ :=
    sourceCtmc_actual_embedded_restart_law S A hA rate hr hlaw hi hZA n x hpos
  have hcanonical : HasLaw sourceCtmcCanonicalHoldingExit
      ((expMeasure ((sourceCtmcExitSuccess S.transition S.transition_row_sum x : ℝ)*rate x)).prod
        (sourceCtmcDiscreteExitMeasure S.transition x)) (L.prod W) :=
    sourceCtmcCanonicalHoldingExit_law S.transition S.transition_row_sum x hx (rate x) (hr x)
  have hgoodmeas : Measurable (fun z : ℕ → E => z 0 = x ∧ sourceCtmcFirstExitIndex z ≠ ⊤) := by
    apply measurableSet_setOfPred.mp
    exact ((measurableSet_singleton x).preimage (measurable_pi_apply 0)).inter
      (((measurableSet_singleton (⊤ : WithTop ℕ)).preimage sourceCtmcFirstExitIndex_measurable).compl)
  have hfst : HasLaw (Prod.fst : (ℕ → E) × (ℕ → ℝ) → (ℕ → E)) L (L.prod W) :=
    measurePreserving_fst.hasLaw
  have hgoodpair : ∀ᵐ q ∂L.prod W, q.1 0 = x ∧ sourceCtmcFirstExitIndex q.1 ≠ ⊤ :=
    (hfst.ae_iff hgoodmeas).mpr (sourceCtmc_canonical_exit_good_ae S.transition S.transition_row_sum x hx)
  have hgood : ∀ᵐ ω ∂μ, (R ω).1 0 = x ∧ sourceCtmcFirstExitIndex (R ω).1 ≠ ⊤ :=
    (hrestart.ae_iff (hgoodmeas.comp measurable_fst)).mpr hgoodpair
  have hfinite : ∀ᵐ ω ∂μ, T ω ≠ ⊤ ∧ sourceMarkovStoppedShift S T x ω 0 = x :=
    sourceMarkovConditionedMeasure_finite_endpoint_ae S T (sourceCtmcEmbeddedIndex_isStoppingTime S n) x
  have hp := sourceCtmc_waits_positive_ae S.measure (fun k ω => S.trajectory ω k) A rate hr hlaw
  have hclock : ∀ᵐ ω ∂μ,
      (∀ k, 0 < sourceCtmcWait (fun k ω => S.trajectory ω k) A k ω) ∧
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => S.trajectory ω k) A) ω = ∞ :=
    Filter.Eventually.filter_mono (sourceCtmc_endpoint_conditioning_absolutelyContinuous S n x).ae_le
      (hp.and hnonexplosion)
  have hidentity : ∀ᵐ ω ∂μ,
      sourceCtmcActualJumpTime S A (n+1) ω ≠ ∞ ∧
      sourceCtmcPathHoldingExit (sourceCtmcActualPath S A ω) n = sourceCtmcCanonicalHoldingExit (R ω) := by
    filter_upwards [hgood,hfinite,hclock] with ω hg hf hc
    cases hU : sourceCtmcEmbeddedIndex (S.trajectory ω) n with
    | top => exact (hf.1 hU).elim
    | coe u =>
      have hshift : (R ω).1 = fun i => S.trajectory ω (u+i) := by
        simp [R,sourceCtmcEmbeddedShift,hU]
      have hx' : S.trajectory ω u = x := by simpa only [hshift,Nat.add_zero] using hg.1
      have he : sourceCtmcFirstExitIndex (fun i => S.trajectory ω (u+i)) ≠ ⊤ := by
        rw [← hshift]
        exact hg.2
      have hu := sourceCtmc_arrivals_unbounded (fun k ω => S.trajectory ω k) A ω hc.1 hc.2
      have hid := sourceCtmc_actual_holding_exit_identity (S.trajectory ω) (fun q => A q ω) hc.1 hu n u hU he
      refine ⟨hid.1, hid.2.trans ?_⟩
      have hrow : (R ω).2 = fun i => A (S.trajectory ω u,u+i) ω := by
        change (fun i => A (x,(sourceCtmcEmbeddedIndex (S.trajectory ω) n).untopD 0+i) ω) = _
        rw [hU]
        rw [hx']
        rfl
      rw [← hshift, ← hrow]
  exact ⟨hidentity.mono (fun _ h => h.1), (hcanonical.fun_comp hrestart).congr (hidentity.mono (fun _ h => h.2))⟩

end ProSto.Poisson
