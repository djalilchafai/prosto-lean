import ProSto.Poisson.PoissonBusParadoxSelectionBias
import ProSto.Poisson.PoissonBusParadoxSourceIdentities
import ProSto.Poisson.PoissonBusParadoxSourceExpectations
import ProSto.Poisson.PoissonBusParadoxCountVariance
import ProSto.Poisson.PoissonBusParadoxFamilySizeBias
import ProSto.Poisson.PoissonBusParadoxArchivedJumpCorrection

/-!
# Autobus / inspection paradox: full mathematical source resolution

Source ch-poisson.tex1102–1187, including mathematical footnotes and archives.
The unqualified nonexponential assertion1134–1135/1171–1172 is false at t=0;
the corrected companion below states it for t>0 and retains the actual t=0
counterexample. Archived1137–1138's "jump times" are corrected to cumulative
residual waits, with an actual counterexample to literal duration/jump-time
identification. No TeX is changed. The bulb footnote is an equality of means,
not a pointwise equality of the remaining lifetime to a deterministic number.
Editorial/empirical claims about nature or aging are not mathematical output
claims of this theorem. The final family-size sampling illustration is
included as an actual finite-population probability identity.

Every field below is a conclusion, never a premise. Inputs are only the
original measurable iid exponential waits on the original probability space.
-/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

structure PoissonBusParadoxCorrectedConclusions
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) : Prop where
  clock : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t) ≤ t ∧
    (t:ℝ) < sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t+1) ∧
    Icc (sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t))
      (sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t+1))=
      Icc (sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t)) t ∪
        Icc t (sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t+1))
  lengths : ∀ t : ℝ≥0, ∀ ω,
    poissonBusIntervalLength t (fun i => E i ω)=
      poissonBusBackward t (fun i => E i ω)+poissonBusForward t (fun i => E i ω) ∧
    poissonBusIntervalLength t (fun i => E i ω)=E (sourcePoissonCount (fun i => E i ω) t) ω
  bounds : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    0 ≤ poissonBusBackward t (fun i => E i ω) ∧
      poissonBusBackward t (fun i => E i ω) ≤ t ∧ 0 < poissonBusForward t (fun i => E i ω)
  joint_event : ∀ᵐ ω ∂P, ∀ (t u v : ℝ), 0 ≤ u → u ≤ t → 0 ≤ v →
    ((u ≤ poissonBusBackward t (fun i => E i ω) ∧ v < poissonBusForward t (fun i => E i ω)) ↔
      sourcePoissonCount (fun i => E i ω) (t+v)-sourcePoissonCount (fun i => E i ω) (t-u)=0)
  window_law : ∀ (t u v : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v),
    HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) (t+v)-sourcePoissonCount (fun i => E i ω) (t-u))
      (poissonMeasure (Real.toNNReal (rate*(u+v)))) P
  joint_tail : ∀ (t u v : ℝ), 0 ≤ u → u ≤ t → 0 ≤ v →
    P {ω | u ≤ poissonBusBackward t (fun i => E i ω) ∧ v < poissonBusForward t (fun i => E i ω)}=
      ENNReal.ofReal (Real.exp (-rate*(u+v)))
  joint_law : ∀ t : ℝ≥0,
    HasLaw (fun ω => (poissonBusBackward t (fun i => E i ω),poissonBusForward t (fun i => E i ω)))
      ((poissonBusBackwardLaw rate t).prod (expMeasure rate)) P
  backward_law : ∀ t : ℝ≥0,
    HasLaw (fun ω => poissonBusBackward t (fun i => E i ω)) (poissonBusBackwardLaw rate t) P
  forward_law : ∀ t : ℝ≥0,
    HasLaw (fun ω => poissonBusForward t (fun i => E i ω)) (expMeasure rate) P
  independent : ∀ t : ℝ≥0, IndepFun (fun ω => poissonBusBackward t (fun i => E i ω))
    (fun ω => poissonBusForward t (fun i => E i ω)) P
  backward_density_atom : ∀ t : ℝ≥0,
    P.map (fun ω => poissonBusBackward t (fun i => E i ω))=
      volume.withDensity ((Icc 0 (t:ℝ)).indicator (fun u : ℝ => ENNReal.ofReal (rate*Real.exp (-rate*u))))+
        ENNReal.ofReal (Real.exp (-rate*t)) • Measure.dirac (t:ℝ)
  backward_strict_tail : ∀ (t u : ℝ), 0 ≤ u → u < t →
    P {ω | u < poissonBusBackward t (fun i => E i ω)}=ENNReal.ofReal (Real.exp (-rate*u))
  backward_atom : ∀ t : ℝ≥0,
    P {ω | poissonBusBackward t (fun i => E i ω)=t}=ENNReal.ofReal (Real.exp (-rate*t))
  atom_origin : ∀ t : ℝ≥0,
    {ω | poissonBusBackward t (fun i => E i ω)=t} =ᵐ[P]
      {ω | t < sourcePoissonArrival (fun i => E i ω) 1}
  first_arrival_tail : ∀ t : ℝ≥0,
    P {ω | t < sourcePoissonArrival (fun i => E i ω) 1}=ENNReal.ofReal (Real.exp (-rate*t))
  positive_jump_null : ∀ t : ℝ, 0 < t → P {ω | ∃ n, sourcePoissonArrival (fun i => E i ω) n=t}=0
  integrable : ∀ t : ℝ≥0,
    Integrable (fun ω => poissonBusBackward t (fun i => E i ω)) P ∧
    Integrable (fun ω => poissonBusForward t (fun i => E i ω)) P ∧
    Integrable (fun ω => poissonBusIntervalLength t (fun i => E i ω)) P
  means : ∀ t : ℝ≥0,
    (∫ ω, poissonBusBackward t (fun i => E i ω) ∂P)=(1-Real.exp (-rate*t))/rate ∧
    (∫ ω, poissonBusForward t (fun i => E i ω) ∂P)=1/rate ∧
    (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)=(1-Real.exp (-rate*t))/rate+1/rate
  strict_layercake : ∀ t : ℝ≥0, (∫ ω, poissonBusBackward t (fun i => E i ω) ∂P)=
    ∫ u in Ioc 0 (t:ℝ), P.real {ω | u < poissonBusBackward t (fun i => E i ω)}
  mean_strict : ∀ t : ℝ, 0 < t → 1/rate < ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P
  mean_atTop : Tendsto (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
    atTop (𝓝 (2/rate))
  mean_zero_right : Tendsto (fun t : ℝ => ∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)
    (𝓝[≥] (0:ℝ)) (𝓝 (1/rate))
  ratio_formula : ∀ t : ℝ, 0 ≤ t →
    (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate)=2-Real.exp (-rate*t)
  ratio_strictMono : StrictMonoOn
    (fun t : ℝ => (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate)) (Ici 0)
  ratio_atTop : Tendsto (fun t : ℝ => (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate))
    atTop (𝓝 2)
  fixed_interval_law : ∀ n : ℕ, HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) (n+1)-
    sourcePoissonArrival (fun i => E i ω) n) (expMeasure rate) P
  fixed_interval_mean : ∀ n : ℕ, (∫ ω, sourcePoissonArrival (fun i => E i ω) (n+1)-
    sourcePoissonArrival (fun i => E i ω) n ∂P)=1/rate
  selected_not_exponential : ∀ (t : ℝ≥0), 0 < t → ∀ q : ℝ, 0 < q →
    ¬HasLaw (fun ω => poissonBusIntervalLength t (fun i => E i ω)) (expMeasure q) P
  zero_selected_exponential : HasLaw (fun ω => poissonBusIntervalLength 0 (fun i => E i ω)) (expMeasure rate) P
  residual_law : ∀ t : ℝ≥0,
    HasLaw (fun ω => poissonBusResidualSequence t (fun i => E i ω)) (sourcePoissonWaitLaw rate) P
  shifted_process_law : ∀ t : ℝ≥0,
    HasLaw (sourcePoissonIidShift E t) (sourcePoissonProcessLaw rate) P
  residual_iid : ∀ t : ℝ≥0, iIndepFun (fun j ω => poissonBusResidualSequence t (fun i => E i ω) j) P
  residual_coordinate_law : ∀ (t : ℝ≥0) (j : ℕ),
    HasLaw (fun ω => poissonBusResidualSequence t (fun i => E i ω) j) (expMeasure rate) P
  residual_past : ∀ t : ℝ≥0,
    IndepFun (fun ω => poissonBusResidualSequence t (fun i => E i ω)) (sourcePoissonIidPast E t) P
  residual_count : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
    sourcePoissonCount (poissonBusResidualSequence t (fun i => E i ω)) s=
      sourcePoissonCount (fun i => E i ω) (t+s)-sourcePoissonCount (fun i => E i ω) t
  residual_arrivals : ∀ (t : ℝ≥0) (ω : Ω) (n : ℕ),
    sourcePoissonArrival (poissonBusResidualSequence t (fun i => E i ω)) (n+1)=
      sourcePoissonArrival (fun i => E i ω) (sourcePoissonCount (fun i => E i ω) t+n+1)-t
  count_dependent : ∀ t : ℝ, 0 < t →
    ¬IndepFun (fun ω => sourcePoissonCount (fun i => E i ω) t) (fun ω i => E i ω) P
  count_variance : ∀ t : ℝ, 0 ≤ t → Var[(fun ω => (sourcePoissonCount (fun i => E i ω) t:ℝ));P]=rate*t
  bulb_mean : ∀ t : ℝ≥0,
    (∫ ω, poissonBusForward t (fun i => E i ω) ∂P)=∫ ω, E 0 ω ∂P
  bulb_not_raw_constant : ∀ t : ℝ≥0,
    P {ω | poissonBusForward t (fun i => E i ω)=1/rate}=0
  family_bias : ∀ {n : ℕ} (size : Fin n → ℕ) [Nonempty (Σ j : Fin n, Fin (size j))] (i : Fin n),
    IsProbabilityMeasure (poissonBusFamilyPersonLaw size) ∧
    poissonBusFamilyPersonLaw size {p | p.1=i}=(size i : ℝ≥0∞)/(∑ j : Fin n, size j : ℕ)

theorem poissonBusParadox_corrected_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    PoissonBusParadoxCorrectedConclusions P E rate := by
  refine {
    clock := ?_
    lengths := fun t ω => ⟨poissonBus_length_eq_sum t _,poissonBus_length_eq_selected_wait t _⟩
    bounds := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
      intro t
      exact poissonBus_clock_bounds _ t t.prop hw.1 hw.2
    joint_event := ?_
    window_law := poissonBus_window_count_hasLaw P E hE rate hr hlaw hind
    joint_tail := poissonBus_joint_tail P E hE rate hr hlaw hind
    joint_law := poissonBus_joint_hasLaw P E hE rate hr hlaw hind
    backward_law := fun t => poissonBus_backward_hasLaw P E hE rate hr hlaw hind t t.prop
    forward_law := poissonBus_forward_hasLaw P E hE rate hr hlaw hind
    independent := poissonBus_backward_forward_independent P E hE rate hr hlaw hind
    backward_density_atom := ?_
    backward_strict_tail := poissonBus_backward_strict_tail P E hE rate hr hlaw hind
    backward_atom := fun t => poissonBus_backward_atom P E hE rate hr hlaw hind t t.prop
    atom_origin := fun t => poissonBus_original_atom_event_ae P E rate hr hlaw hind t t.prop
    first_arrival_tail := fun t => poissonBus_first_arrival_tail P E rate hr (hlaw 0) t t.prop
    positive_jump_null := poissonBus_positive_time_jump_null P E hE rate hr hlaw hind
    integrable := ?_
    means := ?_
    strict_layercake := fun t => poissonBus_backward_strict_layercake P E hE rate hr hlaw hind t t.prop
    mean_strict := poissonBus_original_mean_strict P E hE rate hr hlaw hind
    mean_atTop := poissonBus_original_mean_atTop P E hE rate hr hlaw hind
    mean_zero_right := poissonBus_original_mean_at_zero_right P E hE rate hr hlaw hind
    ratio_formula := poissonBus_original_ratio_formula P E hE rate hr hlaw hind
    ratio_strictMono := poissonBus_original_ratio_strictMonoOn P E hE rate hr hlaw hind
    ratio_atTop := poissonBus_original_ratio_atTop P E hE rate hr hlaw hind
    fixed_interval_law := poissonBus_fixed_interval_hasLaw P E rate hlaw
    fixed_interval_mean := fun n => (poissonBus_fixed_interval_mean P E rate hr hlaw n).2
    selected_not_exponential := poissonBus_positive_time_not_exponential P E hE rate hr hlaw hind
    zero_selected_exponential := poissonBus_zero_time_length_hasLaw P E rate hr hlaw hind
    residual_law := poissonBus_residual_sequence_hasLaw P E hE rate hr hlaw hind
    shifted_process_law := sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind
    residual_iid := poissonBus_residual_independent P E hE rate hr hlaw hind
    residual_coordinate_law := poissonBus_residual_coordinates_hasLaw P E hE rate hr hlaw hind
    residual_past := poissonBus_residual_independent_past P E hE rate hr hlaw hind
    residual_count := poissonBus_actual_shifted_count P E rate hr hlaw hind
    residual_arrivals := fun t ω n => poissonBus_residual_arrival_corrected t _ n
    count_dependent := poissonBus_count_dependent_on_waits P E hE rate hr hlaw hind
    count_variance := poissonBus_count_variance P E hE rate hr hlaw hind
    bulb_mean := poissonBus_bulb_remaining_mean P E hE rate hr hlaw hind
    bulb_not_raw_constant := poissonBus_forward_not_constant_mean P E hE rate hr hlaw hind
    family_bias := @poissonBusParadox_family_size_bias }
  · filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    intro t
    have hb := (sourcePoissonCount_eq_iff_bracket _ t t.prop hw.1 hw.2 _).mp rfl
    exact ⟨hb.1,hb.2,poissonBus_interval_partition _ t t.prop hw.1 hw.2⟩
  · filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    intro t u v hu hut hv
    exact poissonBus_joint_event _ t u v hu hut hv hw.1 hw.2
  · intro t
    exact (poissonBus_backward_hasLaw P E hE rate hr hlaw hind t t.prop).map_eq.trans
      (poissonBus_clipped_density_atom rate t hr t.prop)
  · intro t
    exact ⟨poissonBus_backward_integrable P E hE rate hr hlaw hind t t.prop,
      poissonBus_forward_integrable P E hE rate hr hlaw hind t,
      (poissonBus_length_integrable_mean P E hE rate hr hlaw hind t).1⟩
  · intro t
    exact ⟨poissonBus_backward_mean P E hE rate hr hlaw hind t t.prop,
      poissonBus_forward_mean P E hE rate hr hlaw hind t,
      (poissonBus_length_integrable_mean P E hE rate hr hlaw hind t).2⟩

/-- Full mathematical resolution rather than asserting the false t=0
version of the selected-interval nonexponential claim. -/
theorem poissonBusParadox_full_source_resolved
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    PoissonBusParadoxCorrectedConclusions P E rate ∧
      ¬(∀ t : ℝ≥0, ¬HasLaw (fun ω => poissonBusIntervalLength t (fun i => E i ω)) (expMeasure rate) P) :=
  ⟨poissonBusParadox_corrected_full_source_theorem P E hE rate hr hlaw hind,
    fun h => h 0 (poissonBus_zero_time_length_hasLaw P E rate hr hlaw hind)⟩

end ProSto.Poisson
