import ProSto.Markov.IndependentProductSourceProcess
import ProSto.Markov.DirichletSourceStoppedExpectation

/-! Source `cv-aper`: period one gives eventual positive original powers,
hence irreducibility and positive recurrence of the independent product.
Actual finite meeting and vanishing survival tails are derived afterward. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem coupling_period_one_eventual_positive
    (K : E → E → ℝ) (hK : ∀ x y, 0≤K x y) (hrow : ∀ x, ∑' y, K x y=1)
    (hirr : RealKernelIrreducible K) (z : E) (hd : sourceKernelPeriod K z=1) :
    ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower (realKernelENN K) n x y := by
  intro x y
  obtain ⟨r,hr⟩ := sourceKernelPeriod_one_eventual K hK hrow hirr z hd x y
  refine ⟨r, fun n hn => ?_⟩
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 n x y).mp (hr n hn)

/-- Actual point entrance under any original initial law of a recurrent
irreducible source chain, derived from canonical first-hit probabilities. -/
theorem coupling_sourceChain_hits_point_ae (S : SourceMarkovProcess Ω E)
    (hirr : ∀ x y : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n x y)
    (hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum) (z : E) :
    ∀ᵐ ω ∂S.measure, ∃ n, S.trajectory ω n=z := by
  refine sourceMarkov_ae_of_canonical_all_starts S z (fun η => ∃ n, η n=z) ?_
  intro a
  letI := (canonicalSourceLawFrom S.transition S.transition_row_sum a).probability
  have hz := (sourceStateRecurrent_iff_actual_return S.transition S.transition_row_sum z).mpr (hrec z)
  have hp := sourceStateRecurrent_reachable_hits_back S.transition S.transition_row_sum hz (hirr z a)
  have hh : ∀ᵐ η ∂(canonicalSourceLawFrom S.transition S.transition_row_sum a).measure,
      η∈firstHitAtYEvent (actualFirstReturn z) z := by
    apply (mem_ae_iff_prob_eq_one (firstHitAtYEvent_measurable actualFirstReturn z actualFirstReturn_isFirstHitFamily)).mpr
    exact hp
  filter_upwards [hh] with η hη
  obtain ⟨t,ht,hz⟩ := hη
  exact ⟨t,hz⟩

def couplingDiagonal : Set (E×E) := {p | p.1=p.2}

def independentMeetingTime (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (ω : Ω×Ω') : WithTop ℕ :=
  sourcePathFirstHit couplingDiagonal (independentProductTrajectory S R ω)

theorem independentMeetingTime_isStoppingTime (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hK : R.transition=S.transition) :
    IsStoppingTime (sourceMarkovProcessFiltration (independentProductSourceProcess S R hK)) (independentMeetingTime S R) :=
  sourceMarkovProcess_firstHit_stopping (independentProductSourceProcess S R hK) couplingDiagonal

/-- The product invariant probability and actual recurrence force a diagonal
entrance almost surely. No meeting/finiteness hypothesis is added. -/
theorem independentMeetingTime_finite_ae
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (hpos : ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower S.transition n x y)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun x => μ {x})) (z : E) :
    ∀ᵐ ω ∂S.measure.prod R.measure, independentMeetingTime S R ω<⊤ := by
  let Z := independentProductSourceProcess S R hK
  have hp := independentProductKernel_positiveRecurrent_of_eventualPositive S.transition S.transition_row_sum hpos
    (fun x => μ {x}) hInv (probabilityMeasure_atom_sum μ hprob)
  have hh := coupling_sourceChain_hits_point_ae Z
    (independentProductKernel_irreducible_of_eventualPositive S.transition hpos) hp.1 (z,z)
  filter_upwards [hh] with ω hω
  obtain ⟨n,hn⟩ := hω
  rw [independentMeetingTime, lt_top_iff_ne_top, ne_eq, sourcePathFirstHit_eq_top_iff, not_not]
  refine ⟨n,?_⟩
  change (Z.trajectory ω n).1=(Z.trajectory ω n).2
  rw [hn]

/-- Continuity from above for actual stopping-time survival; infinity is
retained until its probability-zero event has been proved. -/
theorem coupling_stoppingTime_survival_tendsto_zero
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ξ›) (T : Ξ → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hfinite : ∀ᵐ ω ∂P, T ω<⊤) :
    Tendsto (fun n : ℕ => (P {ω | (n : WithTop ℕ)<T ω}).toReal) atTop (𝓝 0) := by
  let A (n : ℕ) : Set Ξ := {ω | (n : WithTop ℕ)<T ω}
  have hA (n : ℕ) : MeasurableSet (A n) := hT.measurableSpace_le _ (hT.measurableSet_gt' n)
  have hmono : Antitone A := by
    intro n m hnm ω hω
    change (n : WithTop ℕ)<T ω
    change (m : WithTop ℕ)<T ω at hω
    exact lt_of_le_of_lt (show (n : WithTop ℕ)≤(m : WithTop ℕ) from by exact_mod_cast hnm) hω
  have he : (⋂ n : ℕ, A n)={ω | T ω=⊤} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h
      cases ht : T ω with
      | top => rfl
      | coe t => have hh := h t; simp [A,ht] at hh
    · intro h n; simp [A,h]
  have hz : P {ω | T ω=⊤}=0 := by
    have hn : ∀ᵐ ω ∂P, T ω≠⊤ := hfinite.mono fun _ h => h.ne
    simpa only [not_not] using ae_iff.mp hn
  have hl := tendsto_measure_iInter_atTop (fun n => (hA n).nullMeasurableSet) hmono ⟨0,measure_ne_top P (A 0)⟩
  rw [he,hz] at hl
  simpa only [Function.comp_def,ENNReal.toReal_zero] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

end ProSto.Markov
