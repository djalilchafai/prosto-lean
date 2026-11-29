import ProSto.Poisson.CountableExponentialClockInfimum

/-!
# Winner index and minimum: joint tail consequences

Source: `exp-compet`, `ch-poisson.tex`, lines 1853–1867. This module starts
from the explicit countable strict-winner events, their almost-sure union,
and the joint tail formula already proved. The index is `none` only on the
null event where no strict winner exists.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

instance countableWinnerIndexMeasurableSpace : MeasurableSpace (Option ℕ) := ⊤

/-- The strict-winner index, recorded as `none` if no strict winner exists. -/
noncomputable def countableWinnerIndex {Ω : Type*} (V : ℕ → Ω → ℝ) (ω : Ω) :
    Option ℕ := by
  classical
  exact if h : ∃ z, ω ∈ countableStrictWinnerEvent V z then
    some (Classical.choose h)
  else none

/-- The selected index equals `some z` exactly on the strict-winner event. -/
theorem countableWinnerIndex_eq_some_iff
    {Ω : Type*} (V : ℕ → Ω → ℝ) (ω : Ω) (z : ℕ) :
    countableWinnerIndex V ω = some z ↔
      ω ∈ countableStrictWinnerEvent V z := by
  classical
  unfold countableWinnerIndex
  by_cases h : ∃ j, ω ∈ countableStrictWinnerEvent V j
  · simp only [h, dite_true]
    constructor
    · intro heq
      have hchoose := Classical.choose_spec h
      have hz : Classical.choose h = z := by simpa using heq
      simpa [hz] using hchoose
    · intro hz
      have hz' := Classical.choose_spec h
      have hEq := countableStrictWinner_unique V ω (Classical.choose h) z hz' hz
      simp [hEq]
  · simp only [h, dite_false]
    constructor
    · intro heq
      cases heq
    · intro hz
      exact False.elim (h ⟨z, hz⟩)

/-- The corresponding real-valued minimum is recovered by `toReal`. -/
noncomputable def countableClockMinimumReal {Ω : Type*}
    (V : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (countableClockMinimumENNReal V ω).toReal

/-- The selected countable index is measurable for the discrete measurable
structure on `Option ℕ`. -/
theorem countableWinnerIndex_measurable
    {Ω : Type*} [MeasurableSpace Ω] (V : ℕ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (V i)) :
    Measurable (countableWinnerIndex V) := by
  classical
  have hAtom (a : Option ℕ) :
      MeasurableSet ((countableWinnerIndex V) ⁻¹' {a}) := by
    cases a with
    | none =>
        have hnone : ((countableWinnerIndex V) ⁻¹' {none}) =
            (⋃ z, countableStrictWinnerEvent V z)ᶜ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_compl_iff, Set.mem_iUnion]
          change (countableWinnerIndex V ω = none) ↔
            ¬ ∃ z, ω ∈ countableStrictWinnerEvent V z
          constructor
          · intro hnone hExists
            obtain ⟨z, hz⟩ := hExists
            have hsome := (countableWinnerIndex_eq_some_iff V ω z).2 hz
            rw [hnone] at hsome
            cases hsome
          · intro hnone
            simp [countableWinnerIndex, hnone]
        rw [hnone]
        exact (MeasurableSet.iUnion fun z =>
          measurableSet_countableStrictWinnerEvent V hMeas z).compl
    | some z =>
        have hsome : ((countableWinnerIndex V) ⁻¹' {some z}) =
            countableStrictWinnerEvent V z := by
          ext ω
          exact countableWinnerIndex_eq_some_iff V ω z
        rw [hsome]
        exact measurableSet_countableStrictWinnerEvent V hMeas z
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  intro s hs
  change MeasurableSet ((countableWinnerIndex V) ⁻¹' s)
  have hpre : (countableWinnerIndex V) ⁻¹' s =
      ⋃ a ∈ s, (countableWinnerIndex V) ⁻¹' {a} := by
    ext ω
    simp [Set.mem_preimage]
  rw [hpre]
  exact MeasurableSet.biUnion (to_countable s) fun a ha => hAtom a

/-- The real minimum, recovered from the ENNReal infimum, is measurable. -/
theorem countableClockMinimumReal_measurable
    {Ω : Type*} [MeasurableSpace Ω] (V : ℕ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (V i)) :
    Measurable (countableClockMinimumReal V) := by
  have hInf : Measurable (fun ω => countableClockMinimumENNReal V ω) := by
    change Measurable (fun ω => ⨅ i, ENNReal.ofReal (V i ω))
    exact Measurable.iInf fun i => ENNReal.measurable_ofReal.comp (hMeas i)
  exact hInf.ennreal_toReal

/-- The winner-index atom has the normalized rate as its probability. -/
theorem countableWinnerIndex_atom_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) :
    P {ω | countableWinnerIndex V ω = some z} =
      ENNReal.ofReal (rates z / ∑' i, rates i) := by
  have hEvent : {ω | countableWinnerIndex V ω = some z} =
      countableStrictWinnerEvent V z := by
    ext ω
    exact countableWinnerIndex_eq_some_iff V ω z
  rw [hEvent]
  exact countable_strict_winner_event_probability P rates V hRates
    hRatesSummable hLaw hMeas hIndep z

/-- The fallback `none` value is taken only on a null event. -/
theorem countableWinnerIndex_none_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    P {ω | countableWinnerIndex V ω = none} = 0 := by
  have hEvent : {ω | countableWinnerIndex V ω = none} =
      (⋃ z, countableStrictWinnerEvent V z)ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · intro hnone h
      obtain ⟨z, hz⟩ := h
      have hsome := (countableWinnerIndex_eq_some_iff V ω z).2 hz
      rw [hnone] at hsome
      cases hsome
    · intro h
      simp [countableWinnerIndex, h]
  rw [hEvent, measure_compl
    (MeasurableSet.iUnion fun z => measurableSet_countableStrictWinnerEvent V hMeas z)
    (measure_ne_top P _), measure_univ,
    countable_strict_winner_union_probability_one P rates V hRates
      hRatesSummable hLaw hMeas hIndep]
  simp

/-- Explicit categorical measure on the countable winner indices, with the
normalized rates as atom weights and no mass at `none`. -/
noncomputable def countableWinnerRateMeasure (rates : ℕ → ℝ) : Measure (Option ℕ) :=
  Measure.sum fun z =>
    ENNReal.ofReal (rates z / ∑' i, rates i) • Measure.dirac (some z)

/-- The categorical measure has the prescribed mass at every winning index. -/
theorem countableWinnerRateMeasure_apply_some
    (rates : ℕ → ℝ) (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (z : ℕ) :
    countableWinnerRateMeasure rates {some z} =
      ENNReal.ofReal (rates z / ∑' i, rates i) := by
  rw [countableWinnerRateMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single z]
  · simp
  · intro i hi
    simp [hi]

/-- The categorical measure gives zero mass to `none`. -/
theorem countableWinnerRateMeasure_apply_none
    (rates : ℕ → ℝ) (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates) :
    countableWinnerRateMeasure rates {none} = 0 := by
  rw [countableWinnerRateMeasure, Measure.sum_apply _ (measurableSet_singleton _)]
  simp [Measure.smul_apply, Measure.dirac_apply]

/-- The distribution of `Z` is exactly the categorical measure with weights
`λz / Λ`; the equality follows by checking all singleton masses. -/
theorem countableWinnerIndex_has_rate_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    HasLaw (countableWinnerIndex V) (countableWinnerRateMeasure rates) P := by
  have hIndexMeas := countableWinnerIndex_measurable V hMeas
  have hMap : P.map (countableWinnerIndex V) = countableWinnerRateMeasure rates := by
    apply Measure.ext_of_singleton
    intro a
    cases a with
    | none =>
        rw [Measure.map_apply_of_aemeasurable hIndexMeas.aemeasurable
          (measurableSet_singleton _),
          countableWinnerRateMeasure_apply_none rates hRates hRatesSummable]
        simpa [Set.preimage] using
          (countableWinnerIndex_none_probability P rates V hRates hRatesSummable
            hLaw hMeas hIndep)
    | some z =>
        rw [Measure.map_apply_of_aemeasurable hIndexMeas.aemeasurable
          (measurableSet_singleton _),
          countableWinnerRateMeasure_apply_some rates hRates hRatesSummable z]
        simpa [Set.preimage] using
          countableWinnerIndex_atom_probability P rates V hRates hRatesSummable
            hLaw hMeas hIndep z
  exact ⟨hIndexMeas.aemeasurable, hMap⟩

/-- Every clock is nonnegative simultaneously almost surely. -/
theorem countable_clocks_all_nonnegative_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P) :
    ∀ᵐ ω ∂P, ∀ i, 0 ≤ V i ω := by
  rw [ae_all_iff]
  intro i
  exact exponential_law_nonnegative_ae P (V i) (rates i) (hLaw i)

/-- Almost surely the real minimum recovered from the ENNReal infimum equals
the clock at its unique strict winning index. -/
theorem countableClockMinimumReal_eq_winning_clock_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ countableStrictWinnerEvent V z ∧
      countableClockMinimumReal V ω = V z ω := by
  filter_upwards [countable_strict_winner_exists_ae P rates V
      hRates hRatesSummable hLaw hMeas hIndep,
    countable_clocks_all_nonnegative_ae P rates V hLaw] with ω hWinner hNonneg
  obtain ⟨z, hz⟩ := hWinner
  have hmin := countableClockMinimumENNReal_eq_of_strictWinner V ω z hz
  have hreal : countableClockMinimumReal V ω = V z ω := by
    simp [countableClockMinimumReal, hmin,
      ENNReal.toReal_ofReal (hNonneg z)]
  refine ⟨z, ⟨hz, hreal⟩, ?_⟩
  intro z' hz'
  exact countableStrictWinner_unique V ω z' z hz'.1 hz

/-- The joint tail formula holds for the real minimum and the selected index,
not only for the auxiliary union of indexed winner events. -/
theorem countableClockMinimumReal_winner_joint_tail_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ countableClockMinimumReal V ω ∧
      countableWinnerIndex V ω = some z} =
      ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t) *
        (rates z / ∑' i, rates i)) := by
  have hNonneg := exponential_law_nonnegative_ae P (V z) (rates z) (hLaw z)
  have hEvent : {ω | t ≤ countableClockMinimumReal V ω ∧
      countableWinnerIndex V ω = some z} =ᵐ[P]
      countableWinnerTailEvent V z t := by
    filter_upwards [hNonneg] with ω hω
    have hω' : 0 ≤ V z ω := by simpa using hω
    have hindex := countableWinnerIndex_eq_some_iff V ω z
    have hmin (hw : ω ∈ countableStrictWinnerEvent V z) :
        countableClockMinimumReal V ω = V z ω := by
      simp [countableClockMinimumReal,
        countableClockMinimumENNReal_eq_of_strictWinner V ω z hw,
        ENNReal.toReal_ofReal hω']
    apply propext
    change (t ≤ countableClockMinimumReal V ω ∧
      countableWinnerIndex V ω = some z) ↔
      (t ≤ V z ω ∧ ω ∈ countableStrictWinnerEvent V z)
    rw [hindex]
    constructor
    · rintro ⟨htm, hw⟩
      exact ⟨by simpa [hmin hw] using htm, hw⟩
    · rintro ⟨htz, hw⟩
      exact ⟨by simpa [hmin hw] using htz, hw⟩
  calc
    P {ω | t ≤ countableClockMinimumReal V ω ∧
        countableWinnerIndex V ω = some z} =
      P (countableWinnerTailEvent V z t) := measure_congr hEvent
    _ = ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t) *
        (rates z / ∑' i, rates i)) := by
          simpa [countableWinnerTailEvent, countableStrictWinnerEvent] using
            countable_clock_winner_joint_formula P rates V hRates
              hRatesSummable hLaw hMeas hIndep z t ht

/-- The real minimum has the exponential tail with the sum of all rates. -/
theorem countableClockMinimumReal_tail_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ countableClockMinimumReal V ω} =
      ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t)) := by
  have hExists := countable_strict_winner_exists_ae P rates V
    hRates hRatesSummable hLaw hMeas hIndep
  have hNonneg := countable_clocks_all_nonnegative_ae P rates V hLaw
  have hEvent : {ω | t ≤ countableClockMinimumReal V ω} =ᵐ[P]
      countableWinningClockTailEvent V t := by
    filter_upwards [hExists, hNonneg] with ω hWinner hClocks
    apply propext
    constructor
    · intro hmin
      obtain ⟨z, hz⟩ := hWinner
      have hwmin : countableClockMinimumReal V ω = V z ω := by
        simp [countableClockMinimumReal,
          countableClockMinimumENNReal_eq_of_strictWinner V ω z hz,
          ENNReal.toReal_ofReal (hClocks z)]
      refine Set.mem_iUnion.mpr ⟨z, ?_⟩
      exact ⟨by simpa [hwmin] using hmin, hz⟩
    · intro htail
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp htail
      have hwmin : countableClockMinimumReal V ω = V z ω := by
        simp [countableClockMinimumReal,
          countableClockMinimumENNReal_eq_of_strictWinner V ω z hz.2,
          ENNReal.toReal_ofReal (hClocks z)]
      simpa [hwmin] using hz.1
  calc
    P {ω | t ≤ countableClockMinimumReal V ω} =
        P (countableWinningClockTailEvent V t) := measure_congr hEvent
    _ = ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t)) :=
        countable_winning_clock_tail_probability P rates V hRates
          hRatesSummable hLaw hMeas hIndep t ht

/-- Tail by winner atom factors into the minimum tail and the normalized
winner-index atom. This is the explicit joint-tail factorization used for the
independence conclusion in the source. -/
theorem countableClockMinimumReal_tail_atom_factorization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ countableClockMinimumReal V ω ∧
      countableWinnerIndex V ω = some z} =
      P {ω | t ≤ countableClockMinimumReal V ω} *
        P {ω | countableWinnerIndex V ω = some z} := by
  rw [countableClockMinimumReal_winner_joint_tail_probability P rates V
      hRates hRatesSummable hLaw hMeas hIndep z t ht,
    countableClockMinimumReal_tail_probability P rates V
      hRates hRatesSummable hLaw hMeas hIndep t ht,
    countableWinnerIndex_atom_probability P rates V
      hRates hRatesSummable hLaw hMeas hIndep z]
  rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem expMeasure_singleton_null (r x : ℝ) :
    expMeasure r {x} = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (measurableSet_singleton x)]
  simp

/-- Each clock, and hence the attained minimum, has no atoms. -/
theorem countableClockMinimumReal_singleton_null
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (x : ℝ) : P {ω | countableClockMinimumReal V ω = x} = 0 := by
  have hWinner := countableClockMinimumReal_eq_winning_clock_ae P rates V
    hRates hRatesSummable hLaw hMeas hIndep
  have hSub : {ω | countableClockMinimumReal V ω = x} ≤ᵐ[P]
      ⋃ z, {ω | V z ω = x} := by
    filter_upwards [hWinner] with ω hω
    obtain ⟨z, ⟨hz, hmin⟩, _⟩ := hω
    intro hx
    exact Set.mem_iUnion.mpr ⟨z, by simpa [hmin] using hx⟩
  have hnull : P (⋃ z, {ω | V z ω = x}) = 0 := by
    apply measure_iUnion_null
    intro z
    have hpre : {ω | V z ω = x} = (V z) ⁻¹' {x} := by
      ext ω
      simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hLaw z).aemeasurable
      (measurableSet_singleton x), (hLaw z).map_eq,
      expMeasure_singleton_null]
  apply le_antisymm
  · exact (measure_mono_ae hSub).trans_eq hnull
  · exact bot_le

/-- The real-valued minimum has the exponential law with total rate. Its
proof uses the joint-tail sum, atomlessness, and measure extensionality on
initial intervals. -/
theorem countableClockMinimumReal_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    HasLaw (countableClockMinimumReal V) (expMeasure (∑' i, rates i)) P := by
  let total : ℝ := ∑' i, rates i
  have htotal : 0 < total := by
    dsimp [total]
    exact hRatesSummable.tsum_pos (fun i => (hRates i).le) 0 (hRates 0)
  have hMMeas : Measurable (countableClockMinimumReal V) :=
    countableClockMinimumReal_measurable V hMeas
  let ν : Measure ℝ := P.map (countableClockMinimumReal V)
  have hνfinite : IsFiniteMeasure ν := by
    change IsFiniteMeasure (P.map (countableClockMinimumReal V))
    rw [Measure.isFiniteMeasure_map_iff hMMeas.aemeasurable]
    infer_instance
  letI : IsProbabilityMeasure (expMeasure total) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure htotal
  have hcdf (x : ℝ) : ν (Iic x) = expMeasure total (Iic x) := by
    by_cases hx : 0 ≤ x
    · have hTail := countableClockMinimumReal_tail_probability P rates V
        hRates hRatesSummable hLaw hMeas hIndep x hx
      have hIioEq : P {ω | countableClockMinimumReal V ω < x} =
          1 - ENNReal.ofReal (Real.exp (-total * x)) := by
        have hset : {ω | countableClockMinimumReal V ω < x} =
            ({ω | x ≤ countableClockMinimumReal V ω})ᶜ := by
          ext ω
          simp [not_le]
        rw [hset, measure_compl (measurableSet_le measurable_const hMMeas)
          (measure_ne_top P _), measure_univ, hTail]
      have hIicEq : P {ω | countableClockMinimumReal V ω ≤ x} =
          P {ω | countableClockMinimumReal V ω < x} := by
        have hAtom := countableClockMinimumReal_singleton_null P rates V hRates
          hRatesSummable hLaw hMeas hIndep x
        have hNe : ∀ᵐ ω ∂P, countableClockMinimumReal V ω ≠ x := by
          rw [ae_iff]
          simpa [ne_eq] using hAtom
        apply measure_congr
        filter_upwards [hNe] with ω hne
        apply propext
        constructor
        · intro hle
          by_contra hnotlt
          have hge : x ≤ countableClockMinimumReal V ω := le_of_not_gt hnotlt
          exact hne (le_antisymm hle hge)
        · exact le_of_lt
      calc
        ν (Iic x) = P {ω | countableClockMinimumReal V ω ≤ x} := by
          change (P.map (countableClockMinimumReal V)) (Iic x) = _
          rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Iic]
          rfl
        _ = P {ω | countableClockMinimumReal V ω < x} := hIicEq
        _ = ENNReal.ofReal (1 - Real.exp (-total * x)) := by
          rw [hIioEq]
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
        _ = expMeasure total (Iic x) := by
          rw [← ProbabilityTheory.ofReal_cdf (expMeasure total) x,
            ProbabilityTheory.cdf_expMeasure_eq htotal x]
          simp [hx, total]
    · have hx' : x < 0 := lt_of_not_ge hx
      have hMNonneg : ∀ ω, 0 ≤ countableClockMinimumReal V ω := by
        intro ω
        exact ENNReal.toReal_nonneg
      have hzero : P {ω | countableClockMinimumReal V ω ≤ x} = 0 := by
        apply measure_mono_null
          (s := {ω | countableClockMinimumReal V ω ≤ x})
          (t := {ω | False})
        · intro ω hω
          exact False.elim (not_lt_of_ge (hMNonneg ω) (lt_of_le_of_lt hω hx'))
        · simp
      calc
        ν (Iic x) = P {ω | countableClockMinimumReal V ω ≤ x} := by
          change (P.map (countableClockMinimumReal V)) (Iic x) = _
          rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Iic]
          rfl
        _ = 0 := hzero
        _ = expMeasure total (Iic x) := by
          rw [← ProbabilityTheory.ofReal_cdf (expMeasure total) x,
            ProbabilityTheory.cdf_expMeasure_eq htotal x]
          simp [hx]
  have hmap : ν = expMeasure total := by
    apply Measure.ext_of_Iic
    exact hcdf
  exact ⟨hMMeas.aemeasurable, by
    change P.map (countableClockMinimumReal V) = expMeasure total
    exact hmap⟩


/-- Restricting to a fixed winner and mapping by the minimum gives the
normalized winner mass times the law of the minimum. Equality is proved on
the generating rays `Ici t`, using the joint tail formula. -/
theorem countableClockMinimumReal_restrict_winner_map
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) (z : ℕ) :
    (P.restrict {ω | countableWinnerIndex V ω = some z}).map
        (countableClockMinimumReal V) =
      ENNReal.ofReal (rates z / ∑' i, rates i) •
        expMeasure (∑' i, rates i) := by
  let total : ℝ := ∑' i, rates i
  have htotal : 0 < total := by
    dsimp [total]
    exact hRatesSummable.tsum_pos (fun i => (hRates i).le) 0 (hRates 0)
  have hMMeas : Measurable (countableClockMinimumReal V) :=
    countableClockMinimumReal_measurable V hMeas
  have hFiberEq : {ω | countableWinnerIndex V ω = some z} =
      countableStrictWinnerEvent V z := by
    ext ω
    exact countableWinnerIndex_eq_some_iff V ω z
  have hFiber : MeasurableSet {ω | countableWinnerIndex V ω = some z} := by
    rw [hFiberEq]
    exact measurableSet_countableStrictWinnerEvent V hMeas z
  have hFinite : IsFiniteMeasure
      ((P.restrict {ω | countableWinnerIndex V ω = some z}).map
        (countableClockMinimumReal V)) := by
    infer_instance
  letI : IsFiniteMeasure
      ((P.restrict {ω | countableWinnerIndex V ω = some z}).map
        (countableClockMinimumReal V)) := hFinite
  have hMinLaw := countableClockMinimumReal_hasLaw P rates V hRates
    hRatesSummable hLaw hMeas hIndep
  apply Measure.ext_of_Ici
  intro t
  rw [Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Ici,
    Measure.smul_apply]
  simp only [smul_eq_mul]
  rw [Measure.restrict_apply (hMMeas measurableSet_Ici)]
  have hLeftSet :
      (countableClockMinimumReal V) ⁻¹' Ici t ∩
          {ω | countableWinnerIndex V ω = some z} =
        {ω | t ≤ countableClockMinimumReal V ω ∧
          countableWinnerIndex V ω = some z} := by
    ext ω
    simp [Set.mem_preimage, Set.mem_setOf_eq]
  rw [hLeftSet]
  by_cases ht : 0 ≤ t
  · rw [countableClockMinimumReal_winner_joint_tail_probability P rates V
        hRates hRatesSummable hLaw hMeas hIndep z t ht]
    have hMinIci : expMeasure total (Ici t) =
        ENNReal.ofReal (Real.exp (-total * t)) := by
      rw [← hMinLaw.map_eq,
        Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Ici]
      exact countableClockMinimumReal_tail_probability P rates V hRates
        hRatesSummable hLaw hMeas hIndep t ht
    rw [hMinIci, mul_comm,
      ENNReal.ofReal_mul (div_nonneg (hRates z).le (le_of_lt htotal))]
  · have ht' : t < 0 := lt_of_not_ge ht
    have hNonneg : ∀ ω, 0 ≤ countableClockMinimumReal V ω := by
      intro ω
      exact ENNReal.toReal_nonneg
    have hEvent : {ω | t ≤ countableClockMinimumReal V ω ∧
        countableWinnerIndex V ω = some z} =
        {ω | countableWinnerIndex V ω = some z} := by
      ext ω
      simp only [Set.mem_setOf_eq]
      constructor
      · exact And.right
      · intro hz
        exact ⟨le_trans (le_of_lt ht') (hNonneg ω), hz⟩
    rw [hEvent, countableWinnerIndex_atom_probability P rates V hRates
      hRatesSummable hLaw hMeas hIndep z]
    have hMinIci : expMeasure total (Ici t) = 1 := by
      rw [← hMinLaw.map_eq,
        Measure.map_apply_of_aemeasurable hMMeas.aemeasurable measurableSet_Ici]
      change P {ω | t ≤ countableClockMinimumReal V ω} = 1
      have hAll : {ω | t ≤ countableClockMinimumReal V ω} = Set.univ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
        exact le_trans (le_of_lt ht') (hNonneg ω)
      rw [hAll, measure_univ]
    rw [hMinIci, mul_one]

/-- For any Borel set of minimum values, the event of that set is independent
of a fixed winner atom. -/
theorem countableClockMinimumReal_measurable_set_winner_atom_factorization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (A : Set ℝ) (hA : MeasurableSet A) (z : ℕ) :
    P ((countableClockMinimumReal V) ⁻¹' A ∩
        {ω | countableWinnerIndex V ω = some z}) =
      P ((countableClockMinimumReal V) ⁻¹' A) *
        P {ω | countableWinnerIndex V ω = some z} := by
  have hMeasM := countableClockMinimumReal_measurable V hMeas
  have hMinLaw := countableClockMinimumReal_hasLaw P rates V hRates
    hRatesSummable hLaw hMeas hIndep
  have hTotalPos : 0 < ∑' i, rates i :=
    hRatesSummable.tsum_pos (fun i => (hRates i).le) 0 (hRates 0)
  have hLeft : P ((countableClockMinimumReal V) ⁻¹' A ∩
      {ω | countableWinnerIndex V ω = some z}) =
      ((P.restrict {ω | countableWinnerIndex V ω = some z}).map
        (countableClockMinimumReal V)) A := by
    rw [Measure.map_apply_of_aemeasurable hMeasM.aemeasurable hA,
      Measure.restrict_apply (hMeasM hA)]
  rw [hLeft, countableClockMinimumReal_restrict_winner_map P rates V
      hRates hRatesSummable hLaw hMeas hIndep z, Measure.smul_apply,
    smul_eq_mul,
    ← hMinLaw.map_eq,
    Measure.map_apply_of_aemeasurable hMeasM.aemeasurable hA,
    countableWinnerIndex_atom_probability P rates V hRates hRatesSummable
      hLaw hMeas hIndep z]
  ring

/-- The minimum and the full `Option ℕ` winner index are independent. The
proof extends the atom formula to arbitrary Borel sets through `Ici`-generated
measure equality, then sums over the countable discrete index space. -/
theorem countableClockMinimumReal_indep_winnerIndex
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P) :
    countableClockMinimumReal V ⟂ᵢ[P] countableWinnerIndex V := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  classical
  let mEvent : Set Ω := (countableClockMinimumReal V) ⁻¹' A
  let indexFiber (a : Option ℕ) : Set Ω :=
    if a ∈ B then (countableWinnerIndex V) ⁻¹' {a} else ∅
  have hmEvent : MeasurableSet mEvent :=
    countableClockMinimumReal_measurable V hMeas hA
  have hIndexMeas := countableWinnerIndex_measurable V hMeas
  have hFiberMeas (a : Option ℕ) : MeasurableSet (indexFiber a) := by
    by_cases ha : a ∈ B
    · simp [indexFiber, ha, hIndexMeas (measurableSet_singleton a)]
    · simp [indexFiber, ha]
  have hFiberDisjoint : Pairwise (fun a b => Disjoint (indexFiber a) (indexFiber b)) := by
    intro a b hab
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
    · simp only [indexFiber, ha, hb, if_pos]
      apply Set.disjoint_left.2
      intro ω hωa hωb
      exact hab (hωa.symm.trans hωb)
    · simp [indexFiber, ha, hb]
    · simp [indexFiber, ha, hb]
    · simp [indexFiber, ha, hb]
  have hUnion : (countableWinnerIndex V) ⁻¹' B = ⋃ a, indexFiber a := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, indexFiber]
    by_cases ha : countableWinnerIndex V ω ∈ B
    · simp [ha]
    · simp [ha]
  have hIntersectMeas (a : Option ℕ) :
      MeasurableSet (mEvent ∩ indexFiber a) := hmEvent.inter (hFiberMeas a)
  have hIntersectDisjoint : Pairwise
      (fun a b => Disjoint (mEvent ∩ indexFiber a) (mEvent ∩ indexFiber b)) :=
    by
      intro a b hab
      apply Set.disjoint_left.2
      intro ω hωa hωb
      by_cases ha : a ∈ B <;> by_cases hb : b ∈ B
      · have hZa : countableWinnerIndex V ω = a := by
          simpa [indexFiber, ha] using hωa.2
        have hZb : countableWinnerIndex V ω = b := by
          simpa [indexFiber, hb] using hωb.2
        exact hab (hZa.symm.trans hZb)
      · simp [indexFiber, ha, hb] at hωb
      · simp [indexFiber, ha, hb] at hωa
      · simp [indexFiber, ha, hb] at hωa
  have hMassExpansion : P ((countableWinnerIndex V) ⁻¹' B) =
      ∑' a, P (indexFiber a) := by
    rw [hUnion]
    exact measure_iUnion hFiberDisjoint hFiberMeas
  have hJointExpansion : P (mEvent ∩ (countableWinnerIndex V) ⁻¹' B) =
      ∑' a, P (mEvent ∩ indexFiber a) := by
    rw [hUnion, inter_iUnion]
    exact measure_iUnion hIntersectDisjoint hIntersectMeas
  have hTerm (a : Option ℕ) :
      P (mEvent ∩ indexFiber a) = P mEvent * P (indexFiber a) := by
    cases a with
    | none =>
        by_cases ha : none ∈ B
        · have hNone := countableWinnerIndex_none_probability P rates V
            hRates hRatesSummable hLaw hMeas hIndep
          have hFiberNull : P (indexFiber none) = 0 := by
            simp only [indexFiber, if_pos ha]
            have hEq : (countableWinnerIndex V) ⁻¹' {none} =
                {ω | countableWinnerIndex V ω = none} := by
              ext ω
              simp
            rw [hEq]
            exact hNone
          have hJointNull : P (mEvent ∩ indexFiber none) = 0 := by
            apply le_antisymm
            · calc
                P (mEvent ∩ indexFiber none) ≤ P (indexFiber none) :=
                  measure_mono Set.inter_subset_right
                _ = 0 := hFiberNull
            · exact bot_le
          rw [hJointNull, hFiberNull, mul_zero]
        · simp [indexFiber, ha]
    | some z =>
        by_cases ha : some z ∈ B
        · simpa [mEvent, indexFiber, ha, Set.inter_comm, Set.preimage] using
            countableClockMinimumReal_measurable_set_winner_atom_factorization
              P rates V hRates hRatesSummable hLaw hMeas hIndep A hA z
        · simp [indexFiber, ha]
  rw [hJointExpansion, tsum_congr hTerm, ENNReal.tsum_mul_left,
    ← hMassExpansion]


end ProSto.Poisson


