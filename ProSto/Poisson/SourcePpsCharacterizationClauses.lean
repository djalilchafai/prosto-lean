import ProSto.Poisson.PpsCharacterizationFullSourceTheorem
import ProSto.Poisson.PpsCharacterizationRecoveredIidWaits
import ProSto.Poisson.PpsCharacterizationRecoveredClockReconstruction
import ProSto.Poisson.PpsCharacterizationInfinitesimalEventBridge
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw
import ProSto.Poisson.PpsWeakMarkovFullSourceTheorem
import ProSto.Poisson.SourcePoissonClockNonexplosion
import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity
import ProSto.Poisson.SourcePoissonFinitePast
import ProSto.Poisson.SourcePoissonNaturalPast
import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Poisson.BernoulliPoissonSourcePoissonObservationLaw

/-!
# Theorem `pps-carac`, clause by clause (`ch-poisson.tex` 827–871)

Setting (827–831): `N : Ω → ℝ → ℕ`, measurable at each time `t ≥ 0`, with
`N_0 = 0` a.s. and a.s. nondecreasing, right-continuous paths on `ℝ_+`.
For every `λ > 0` the three clauses are equivalent (`source_pps_carac`):

* (i) 833–838, *Comptage*: `N` is a.s. the counting process of tops spaced by
  iid `Exp(λ)` durations (`PpsSourceCounting`); equivalently (the
  "autrement dit"), its jumps are `+1` and its inter-jump times (the actual
  differences of its level-hitting times) are iid `Exp(λ)`
  (`source_pps_counting_iff_unit_jumps_iid_exp`).
* (ii) 839–843: independent increments over every grid
  `0 ≤ t_0 ≤ ⋯ ≤ t_n`, with laws `Poi(λ(t_i - t_{i-1}))`; joint law is the
  product of these Poisson laws.
* (iii) 844–850: independent increments and, uniformly in `t ≥ 0`,
  `P(ΔN = 0) = 1 - λε + o(ε)`, `P(ΔN = 1) = λε + o(ε)` as `ε → 0+`.

Also: stationarity of increments (854–857), the infinitesimal comparison with
a Bernoulli step of parameter `ελ` (862–863), and the proof of (i) ⇒ (ii)
from the weak Markov property and `N_t ~ Poi(λt)` (868–871).
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- `ch-poisson.tex` 827–852: the three clauses are equivalent, for every `λ > 0`,
under exactly the source's assumptions on `N`. -/
theorem source_pps_carac
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) :
    ∀ rate : ℝ, 0 < rate →
      List.TFAE [PpsSourceCounting P N rate, PpsSourcePoissonIncrements P N rate,
        PpsSourceInfinitesimalBernoulli P N rate] :=
  fun rate hr => pps_carac_full_source P N rate hr hN hzero hmono hcont

/-- The hypotheses of `pps-carac` and clause (i) are satisfiable by the actual
course process built on iid `Exp(λ)` waits (non-vacuity). -/
theorem source_pps_carac_nonvacuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    let N : Ω → ℝ → ℕ := fun ω t => sourcePoissonCount (fun i => E i ω) t
    (∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t)) ∧
    (∀ᵐ ω ∂P, N ω 0 = 0) ∧
    (∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) ∧
    PpsSourceCounting P N rate := by
  intro N
  have hgood := sourcePoisson_clock_good_ae P E rate hr hlaw hind
  refine ⟨fun t _ => sourcePoissonCount_measurable_of_waits E hE t, ?_, ?_, ?_,
    ⟨E, hE, hlaw, hind, Eventually.of_forall fun ω t _ => rfl⟩⟩
  · filter_upwards [hgood] with ω hω
    exact sourcePoissonCount_zero _ hω.1 hω.2
  · filter_upwards [hgood] with ω hω s t hs hst
    exact sourcePoissonCount_mono _ s t hs hst hω.1 hω.2
  · filter_upwards with ω t _
    obtain ⟨b, hb, hconst⟩ := sourcePoissonCount_rightLocallyConstant (fun i => E i ω) t
    apply tendsto_const_nhds.congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with u hu htu
    exact (hconst u htu hu).symm

/-! ## Clause (i): counting; jumps `+1` and iid `Exp(λ)` inter-jump times -/

/-- `ch-poisson.tex` 833–834, clause (i) written out. -/
theorem source_pps_counting_clause_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ) :
    PpsSourceCounting P N rate ↔
      ∃ E : ℕ → Ω → ℝ, (∀ i, Measurable (E i)) ∧
        (∀ i, HasLaw (E i) (expMeasure rate) P) ∧ iIndepFun E P ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → N ω t = sourcePoissonCount (fun i => E i ω) t :=
  Iff.rfl

/-- Every jump of the path `p` on `(0,∞)` has size at most one: just before
any `t > 0`, `p t ≤ p s + 1`. -/
def SourcePathUnitJumps (p : ℝ → ℕ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ᶠ s in 𝓝[<] t, p t ≤ p s + 1

theorem sourcePoissonCount_unit_jump (w : ℕ → ℝ) (hp : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ) (ht : 0 < t) :
    ∀ᶠ s in 𝓝[<] t, sourcePoissonCount w t ≤ sourcePoissonCount w s + 1 := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht.le hp hu (sourcePoissonCount w t)).mp rfl
  have hA0 : sourcePoissonArrival w 0 = 0 := by simp [sourcePoissonArrival]
  rcases hb.1.lt_or_eq with hlt | heq
  · filter_upwards [Ioo_mem_nhdsLT (max_lt hlt ht)] with s hs
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs.1.le
    have hc : sourcePoissonCount w s = sourcePoissonCount w t :=
      (sourcePoissonCount_eq_iff_bracket w s hs0 hp hu _).mpr
        ⟨(le_max_left _ _).trans hs.1.le, hs.2.trans hb.2⟩
    omega
  · have hne : sourcePoissonCount w t ≠ 0 := by
      intro h0; rw [h0, hA0] at heq; linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hAm : sourcePoissonArrival w (m+1) = t := by rw [show m+1 = sourcePoissonCount w t from hm.symm]; exact heq
    have hlt : sourcePoissonArrival w m < t := by
      rw [← hAm]; exact sourcePoissonArrival_strictMono w hp (Nat.lt_succ_self m)
    filter_upwards [Ioo_mem_nhdsLT (max_lt hlt ht)] with s hs
    have hs0 : 0 ≤ s := (le_max_right _ _).trans hs.1.le
    have hc : sourcePoissonCount w s = m :=
      (sourcePoissonCount_eq_iff_bracket w s hs0 hp hu m).mpr
        ⟨(le_max_left _ _).trans hs.1.le, hs.2.trans_eq hAm.symm⟩
    omega

/-- `ch-poisson.tex` 835–838 ("autrement dit"): under the theorem's path
assumptions, clause (i) holds iff almost surely the jumps of `N` are `+1` and
the actual inter-jump times `ppsSourceRecoveredWait N i` (differences of the
successive level-hitting times `inf {t ≥ 0 : N_t ≥ i}`) are iid `Exp(λ)`. -/
theorem source_pps_counting_iff_unit_jumps_iid_exp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hcont : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt (N ω) (Ici t) t) :
    PpsSourceCounting P N rate ↔
      ((∀ᵐ ω ∂P, SourcePathUnitJumps (N ω)) ∧
        (∀ i, HasLaw (ppsSourceRecoveredWait N i) (expMeasure rate) P) ∧
        iIndepFun (ppsSourceRecoveredWait N) P) := by
  constructor
  · intro hI
    have hII := pps_source_counting_implies_poisson_increments P N rate hr hI
    refine ⟨?_, pps_source_recovered_waits_iid P N rate hr hN hzero hmono hII⟩
    obtain ⟨E, hE, hlaw, hind, hrep⟩ := hI
    filter_upwards [hrep, sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω hg
    intro t ht
    filter_upwards [sourcePoissonCount_unit_jump _ hg.1 hg.2 t ht, Ioo_mem_nhdsLT ht]
      with s hs hs0
    rw [hω t ht.le, hω s hs0.1.le]
    exact hs
  · rintro ⟨-, hlaw, hind⟩
    refine ⟨ppsSourceRecoveredWait N, ppsSourceRecoveredWait_measurable N hN, hlaw, hind, ?_⟩
    filter_upwards [sourcePoisson_clock_good_ae P _ rate hr hlaw hind, hmono, hcont]
      with ω hg hm hc
    have hrec := pps_recovered_clock_reconstructs (fun t : ℝ≥0 => N ω (t : ℝ))
      (pps_nonnegative_path_monotone (N ω) hm) (pps_nonnegative_path_rightContinuous (N ω) hc)
      hg.1 hg.2
    intro t ht
    exact (congrFun hrec ⟨t, ht⟩).symm

/-! ## Clause (ii): independent Poisson increments -/

/-- `ch-poisson.tex` 839–843, clause (ii) written out, and its joint form: over
any grid `0 ≤ t_0 ≤ ⋯ ≤ t_n` the increments are independent with laws
`Poi(λ(t_{i+1}-t_i))`, i.e. their joint law is the product of these laws. -/
theorem source_pps_poisson_increments_clause
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) :
    (PpsSourcePoissonIncrements P N rate ↔
      (∀ n : ℕ, ∀ time : Fin (n + 1) → ℝ, (∀ i, 0 ≤ time i) →
        (∀ i : Fin n, time i.castSucc ≤ time i.succ) →
        iIndepFun (fun i : Fin n => fun ω => N ω (time i.succ) - N ω (time i.castSucc)) P) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        HasLaw (fun ω => N ω t - N ω s) (poissonMeasure (Real.toNNReal (rate*(t-s)))) P) ∧
    (PpsSourcePoissonIncrements P N rate →
      ∀ n : ℕ, ∀ time : Fin (n + 1) → ℝ, (∀ i, 0 ≤ time i) →
        (∀ i : Fin n, time i.castSucc ≤ time i.succ) →
        HasLaw (fun ω (i : Fin n) => N ω (time i.succ) - N ω (time i.castSucc))
          (Measure.pi (fun i : Fin n =>
            poissonMeasure (Real.toNNReal (rate*(time i.succ - time i.castSucc))))) P) := by
  refine ⟨Iff.rfl, ?_⟩
  intro hII n time h0 hgrid
  exact (hII.1 n time h0 hgrid).hasLaw_pi
    (fun i => hII.2 _ _ (h0 i.castSucc) (hgrid i))

/-- `ch-poisson.tex` 854–857: under (ii) the increments are stationary (their law
only depends on the duration `t - s`, and equals that of `N_{t-s} - N_0`),
independent, and Poisson: a PAIS with Poisson laws. -/
theorem source_pps_stationary_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hII : PpsSourcePoissonIncrements P N rate) :
    (∀ s t s' t' : ℝ, 0 ≤ s → s ≤ t → 0 ≤ s' → s' ≤ t' → t - s = t' - s' →
      P.map (fun ω => N ω t - N ω s) = P.map (fun ω => N ω t' - N ω s')) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      P.map (fun ω => N ω t - N ω s) = P.map (fun ω => N ω (t - s) - N ω 0)) ∧
    PpsIndependentIncrementFamilies P N ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t →
      HasLaw (fun ω => N ω t - N ω s) (poissonMeasure (Real.toNNReal (rate*(t-s)))) P) := by
  refine ⟨?_, ?_, hII.1, hII.2⟩
  · intro s t s' t' hs hst hs' hst' hd
    rw [(hII.2 s t hs hst).map_eq, (hII.2 s' t' hs' hst').map_eq, hd]
  · intro s t hs hst
    rw [(hII.2 s t hs hst).map_eq, (hII.2 0 (t-s) le_rfl (by linarith)).map_eq, sub_zero]

/-! ## Clause (iii): infinitesimal Bernoulli -/

/-- `ch-poisson.tex` 844–850, clause (iii) written out: independent increments
and, uniformly in `t ≥ 0`, `P(N_{t+ε}-N_t = 0) = 1-λε+o(ε)` and
`P(N_{t+ε}-N_t = 1) = λε+o(ε)` as `ε → 0+`. -/
theorem source_pps_infinitesimal_clause_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → ℝ → ℕ) (rate : ℝ) :
    PpsSourceInfinitesimalBernoulli P N rate ↔
      PpsIndependentIncrementFamilies P N ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
        |((P {ω | N ω (t+ε) - N ω t = 0}).toReal - (1 - rate * ε)) / ε| < η) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
        |((P {ω | N ω (t+ε) - N ω t = 1}).toReal - rate * ε) / ε| < η) :=
  Iff.rfl

/-- `ch-poisson.tex` 862–863: property (iii) is an infinitesimal comparison with
a Bernoulli step of parameter `ελ` (atoms `1-λε` at `0`, `λε` at `1`, none
above): uniformly in `t ≥ 0`, all three atom probabilities of `N_{t+ε}-N_t`
(`= 0`, `= 1`, `≥ 2`) agree with the Bernoulli ones up to `o(ε)`. -/
theorem source_pps_infinitesimal_bernoulli_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ t : ℝ, 0 ≤ t →
      |((P {ω | N ω (t+ε) - N ω t = 0}).toReal - (1 - rate * ε)) / ε| < η ∧
      |((P {ω | N ω (t+ε) - N ω t = 1}).toReal - rate * ε) / ε| < η ∧
      |((P {ω | 2 ≤ N ω (t+ε) - N ω t}).toReal - 0) / ε| < η := by
  classical
  let delta : ℝ → ℝ → Ω → ℕ := fun t ε ω => if 0 ≤ t ∧ 0 ≤ ε then N ω (t+ε) - N ω t else 0
  have hdm : ∀ t ε, Measurable (delta t ε) := by
    intro t ε
    by_cases h : 0 ≤ t ∧ 0 ≤ ε
    · have he : delta t ε = fun ω => N ω (t+ε) - N ω t := by
        funext ω; simp only [delta, ite_eq_left h]
      rw [he]
      exact (hN _ (add_nonneg h.1 h.2)).sub (hN _ h.1)
    · have he : delta t ε = fun _ => 0 := by
        funext ω; simp only [delta, ite_eq_right h]
      rw [he]; exact measurable_const
  have heq : ∀ t ε : ℝ, 0 ≤ t → 0 < ε → delta t ε = fun ω => N ω (t+ε) - N ω t := by
    intro t ε ht hε
    funext ω; simp only [delta, ite_eq_left (And.intro ht hε.le)]
  have hb : PpsIncrementFirstOrderBounds P delta rate := by
    obtain ⟨h0, h1⟩ := hIII.2
    refine ⟨fun η hη => ?_, fun η hη => ?_⟩
    · filter_upwards [h0 η hη, self_mem_nhdsWithin] with ε hε hpos t ht
      have := hε t ht
      simp only [ppsIncrementZeroProbability, ppsRealIncrementAtomProbability] at this ⊢
      rw [heq t ε ht hpos]; exact this
    · filter_upwards [h1 η hη, self_mem_nhdsWithin] with ε hε hpos t ht
      have := hε t ht
      simp only [ppsIncrementOneProbability, ppsRealIncrementAtomProbability] at this ⊢
      rw [heq t ε ht hpos]; exact this
  have hmulti := pps_multi_jump_event_uniform_littleO_of_property_iv P delta rate hdm hb
  intro η hη
  filter_upwards [hIII.2.1 η hη, hIII.2.2 η hη, hmulti η hη, self_mem_nhdsWithin]
    with ε h0 h1 h2 hpos t ht
  refine ⟨h0 t ht, h1 t ht, ?_⟩
  have := h2 t ht
  simp only [ppsIncrementMultiProbability] at this
  rw [heq t ε ht hpos] at this
  simpa using this

/-! ## Proof of (i) ⇒ (ii) -/

/-- `ch-poisson.tex` 868–871: (i) ⇒ (ii). For the actual counting process on
iid `Exp(λ)` waits, the weak Markov property gives that the shifted process
`(N_{s+u} - N_s)_u` is again a simple Poisson process independent of the
past up to `s`, and lemma `stato` (iv) gives `N_u ~ Poi(λu)`; hence
`N_t - N_s ~ Poi(λ(t-s))`, with independent increments; and the implication
transports to any `N` satisfying (i). -/
theorem source_pps_counting_implies_increments_proof
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ s : ℝ≥0,
      HasLaw (sourcePoissonIidShift E s) (sourcePoissonProcessLaw rate) P ∧
      Indep (MeasurableSpace.comap (sourcePoissonIidShift E s) inferInstance)
        (sourcePoissonIidPastSigma E s) P) ∧
    (∀ (s t : ℝ≥0), s ≤ t → ∀ ω, sourcePoissonIidShift E s ω (t - s) =
      sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω s) ∧
    (∀ (u : ℝ) (hu : 0 ≤ u), HasLaw (fun ω => sourcePoissonCount (fun k => E k ω) u)
      (poissonMeasure ⟨rate*u, mul_nonneg hr.le hu⟩) P) ∧
    (∀ (s t : ℝ≥0), s ≤ t →
      HasLaw (fun ω => sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω s)
        (poissonMeasure (Real.toNNReal (rate*((t : ℝ)-(s : ℝ))))) P) ∧
    (∀ (N : Ω → ℝ → ℕ), PpsSourceCounting P N rate → PpsSourcePoissonIncrements P N rate) := by
  have hM := pps_markov_faible_full_source P E hE rate hr hlaw hind
  refine ⟨fun s => ⟨(hM.2.2.1 s).1, (hM.2.2.1 s).2.1⟩, ?_,
    fun u hu => sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind u hu,
    fun s t hst => pps_counting_increment_poisson_law P E hE rate hr hlaw hind s t hst,
    fun N hI => pps_source_counting_implies_poisson_increments P N rate hr hI⟩
  intro s t hst ω
  unfold sourcePoissonIidShift sourcePoissonShiftedPath sourcePoissonIidPath sourcePoissonPath
  rw [← NNReal.coe_add, add_tsub_cancel_of_le hst]

end ProSto.Poisson
