import ProSto.Poisson.PoissonBusParadoxBackwardLaw

/-! Saturation atoms, deterministic-time null events and the genuine t=0
counterexample to an unqualified nonexponential selected-interval claim. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_backward_law_singleton (rate t x : ℝ) (hr : 0 < rate) (ht : 0 ≤ t) :
    poissonBusBackwardLaw rate t {x}=
      if x=t then ENNReal.ofReal (Real.exp (-rate*t)) else 0 := by
  rw [poissonBus_clipped_density_atom rate t hr ht,Measure.add_apply,Measure.smul_apply]
  have hd : volume.withDensity ((Icc 0 t).indicator
      (fun u : ℝ => ENNReal.ofReal (rate*Real.exp (-rate*u)))) {x}=0 := by
    rw [withDensity_apply _ (measurableSet_singleton x)]
    simp
  rw [hd,zero_add]
  by_cases hx : x=t <;> simp [hx,Measure.dirac_apply]

theorem poissonBus_backward_strict_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t u : ℝ) (hu : 0 ≤ u) (hut : u < t) :
    P {ω | u < poissonBusBackward t (fun i => E i ω)}=
      ENNReal.ofReal (Real.exp (-rate*u)) := by
  have hU := poissonBus_backward_hasLaw P E hE rate hr hlaw hind t (hu.trans hut.le)
  have hm : Measurable (fun x : ℝ => min x t) := measurable_id.min measurable_const
  have he : (fun x : ℝ => min x t) ⁻¹' Ioi u=Ioi u := by
    ext x
    simp [lt_min_iff,hut]
  calc
    _ = poissonBusBackwardLaw rate t (Ioi u) := by
      rw [← hU.map_eq,Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Ioi]
      rfl
    _ = expMeasure rate (Ioi u) := by rw [poissonBusBackwardLaw,Measure.map_apply hm measurableSet_Ioi,he]
    _ = _ := by simpa only [neg_mul] using ExponentialMemorylessnessForward.expMeasure_tail hr hu

theorem poissonBus_backward_atom
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    P {ω | poissonBusBackward t (fun i => E i ω)=t}=
      ENNReal.ofReal (Real.exp (-rate*t)) := by
  have hU := poissonBus_backward_hasLaw P E hE rate hr hlaw hind t ht
  calc
    _ = poissonBusBackwardLaw rate t {t} := by
      rw [← hU.map_eq,Measure.map_apply_of_aemeasurable hU.aemeasurable (measurableSet_singleton t)]
      rfl
    _ = _ := by simp [poissonBus_backward_law_singleton rate t t hr ht]

theorem poissonBus_first_arrival_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : ℕ → Ω → ℝ)
    (rate : ℝ) (hr : 0 < rate)
    (hfirst : HasLaw (E 0) (expMeasure rate) P) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t < sourcePoissonArrival (fun i => E i ω) 1}=
      ENNReal.ofReal (Real.exp (-rate*t)) := by
  simp only [sourcePoissonArrival,Finset.sum_range_one]
  calc
    _ = expMeasure rate (Ioi t) := by
      rw [← hfirst.map_eq,Measure.map_apply_of_aemeasurable hfirst.aemeasurable measurableSet_Ioi]
      rfl
    _ = _ := by simpa only [neg_mul] using ExponentialMemorylessnessForward.expMeasure_tail hr ht

theorem poissonBus_zero_time_length_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    HasLaw (fun ω => poissonBusIntervalLength 0 (fun i => E i ω)) (expMeasure rate) P := by
  apply (hlaw 0).congr
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  exact (poissonBus_at_zero _ hw.1 hw.2).2.2

theorem poissonBus_backward_zero_iff_arrival (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    poissonBusBackward t w=0 ↔ ∃ n : ℕ, sourcePoissonArrival w n=t := by
  constructor
  · intro hz
    refine ⟨sourcePoissonCount w t,?_⟩
    dsimp [poissonBusBackward] at hz
    linarith
  · rintro ⟨n,hn⟩
    have hc : sourcePoissonCount w t=n := by
      apply (sourcePoissonCount_eq_iff_bracket w t ht hp hu n).mpr
      refine ⟨hn.le,?_⟩
      rw [← hn]
      exact sourcePoissonArrival_strictMono w hp (Nat.lt_succ_self n)
    simp [poissonBusBackward,hc,hn]

theorem poissonBus_positive_time_jump_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 < t) :
    P {ω | ∃ n : ℕ, sourcePoissonArrival (fun i => E i ω) n=t}=0 := by
  have hU := poissonBus_backward_hasLaw P E hE rate hr hlaw hind t ht.le
  have he : {ω | ∃ n : ℕ, sourcePoissonArrival (fun i => E i ω) n=t} =ᵐ[P]
      {ω | poissonBusBackward t (fun i => E i ω)=0} := by
    filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    exact propext (poissonBus_backward_zero_iff_arrival _ t ht.le hw.1 hw.2).symm
  rw [measure_congr he]
  calc
    _ = poissonBusBackwardLaw rate t {0} := by
      rw [← hU.map_eq,Measure.map_apply_of_aemeasurable hU.aemeasurable (measurableSet_singleton 0)]
      rfl
    _ = 0 := by rw [poissonBus_backward_law_singleton rate t 0 hr ht.le,if_neg (ne_of_lt ht)]

/-- Actual canonical model, not an assumed output-law contract. The
unqualified active1171–1172/archived1134–1135 nonexponential assertion needs
the positive-time qualification supplied in the corrected companion. -/
theorem poissonBus_zero_time_source_counterexample :
    IsProbabilityMeasure (sourcePoissonWaitLaw 1) ∧
      HasLaw (poissonBusIntervalLength 0) (expMeasure 1) (sourcePoissonWaitLaw 1) ∧
      ¬(∀ t : ℝ≥0, ¬HasLaw (poissonBusIntervalLength t) (expMeasure 1) (sourcePoissonWaitLaw 1)) := by
  letI := sourcePoissonWaitLaw_isProbability 1 (by norm_num)
  have hh := poissonBus_zero_time_length_hasLaw (sourcePoissonWaitLaw 1)
    (fun n w => w n) 1 (by norm_num) (sourcePoissonWaitLaw_coordinate_law 1 (by norm_num))
      (sourcePoissonWaitLaw_independent 1 (by norm_num))
  exact ⟨inferInstance,hh,fun h => h 0 hh⟩

/-- The bulb footnote is correct in expectation. Reading it as equality of
the random remaining lifetime to its mean would be false: that event is null. -/
theorem poissonBus_forward_not_constant_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) : P {ω | poissonBusForward t (fun i => E i ω)=1/rate}=0 := by
  have hV := poissonBus_forward_hasLaw P E hE rate hr hlaw hind t
  calc
    _ = expMeasure rate {1/rate} := by
      rw [← hV.map_eq,Measure.map_apply_of_aemeasurable hV.aemeasurable (measurableSet_singleton (1/rate))]
      rfl
    _ = 0 := poissonBus_exp_singleton _ _

end ProSto.Poisson
