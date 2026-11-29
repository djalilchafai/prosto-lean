import ProSto.Poisson.CountableExponentialClockWinnerLaw

/-!
# Reindexing countably infinite exponential clock families

Source: `ch-poisson.tex`, Lemma `exp-compet`, lines 1832–1867. The existing
countable proof is indexed by `ℕ`. For an infinite countable index type, this
module transports that proof through an explicit equivalence with `ℕ`, keeping
the rates and clocks attached to their original indices. Finite index types are handled separately in
`CountableExponentialClockFiniteIndex`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- An equivalence used to list a countably infinite type without repetitions. -/
noncomputable def infiniteCountableIndexEquivNat (E : Type*) [Countable E] [Infinite E] :
    E ≃ ℕ := Classical.choice (nonempty_equiv_of_countable (α := E) (β := ℕ))

/-- The ENNReal infimum of a clock family indexed by an arbitrary type. -/
noncomputable def indexedClockMinimumENNReal {E Ω : Type*}
    (V : E → Ω → ℝ) (ω : Ω) : ℝ≥0∞ := ⨅ z, ENNReal.ofReal (V z ω)

/-- The real-valued version of the indexed infimum. -/
noncomputable def indexedClockMinimumReal {E Ω : Type*}
    (V : E → Ω → ℝ) (ω : Ω) : ℝ := (indexedClockMinimumENNReal V ω).toReal

/-- Reindexing the infimum through an equivalence does not change its value. -/
theorem indexedClockMinimumENNReal_eq_of_equiv
    {E Ω : Type*} (e : ℕ ≃ E) (V : E → Ω → ℝ) (ω : Ω) :
    indexedClockMinimumENNReal V ω =
      countableClockMinimumENNReal (fun i => V (e i)) ω := by
  unfold indexedClockMinimumENNReal countableClockMinimumENNReal
  symm
  exact e.iInf_congr (fun i => rfl)

/-- For a countably infinite type, the law of the infimum follows by the
source's countable-`ℕ` theorem after reindexing rates and clocks bijectively. -/
theorem indexedClockMinimumReal_hasLaw_of_infinite_countable
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    HasLaw (indexedClockMinimumReal V)
      (expMeasure (∑' z, rates z)) P := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hRatesNat : ∀ n, 0 < ratesNat n := fun n => hRates (e.symm n)
  have hSummableNat : Summable ratesNat := by
    exact (e.symm.summable_iff).mpr hRatesSummable
  have hLawNat : ∀ n, HasLaw (VNat n) (expMeasure (ratesNat n)) P :=
    fun n => hLaw (e.symm n)
  have hMeasNat : ∀ n, Measurable (VNat n) := fun n => hMeas (e.symm n)
  have hIndepNat : iIndepFun VNat P := hIndep.precomp e.symm.injective
  have hMin : indexedClockMinimumReal V = countableClockMinimumReal VNat := by
    funext ω
    unfold indexedClockMinimumReal countableClockMinimumReal
    rw [indexedClockMinimumENNReal_eq_of_equiv e.symm V ω]
  have hTotal : (∑' n, ratesNat n) = ∑' z, rates z := e.symm.tsum_eq rates
  rw [hMin, ← hTotal]
  exact countableClockMinimumReal_hasLaw P ratesNat VNat hRatesNat hSummableNat
    hLawNat hMeasNat hIndepNat

/-- A strict winner for a family indexed by `E`. -/
def indexedStrictWinnerEvent {E Ω : Type*} (V : E → Ω → ℝ) (z : E) : Set Ω :=
  {ω | ∀ z', z' ≠ z → V z ω < V z' ω}

/-- The winning index of an infinite countable family, transported from the
source's `Option ℕ` representation to `Option E`. -/
noncomputable def indexedClockWinnerIndex {E Ω : Type*} [Countable E] [Infinite E]
    (V : E → Ω → ℝ) : Ω → Option E := by
  let e := infiniteCountableIndexEquivNat E
  exact fun ω => Option.map e.symm
    (countableWinnerIndex (fun n => V (e.symm n)) ω)

/-- The transported winner index equals `z` exactly when the `ℕ`-indexed
family's winner is the corresponding code. -/
theorem indexedClockWinnerIndex_eq_some_iff
    {E Ω : Type*} [Countable E] [Infinite E]
    (V : E → Ω → ℝ) (ω : Ω) (z : E) :
    indexedClockWinnerIndex V ω = some z ↔
      countableWinnerIndex (fun n => V ((infiniteCountableIndexEquivNat E).symm n)) ω =
        some (infiniteCountableIndexEquivNat E z) := by
  let e := infiniteCountableIndexEquivNat E
  change Option.map e.symm (countableWinnerIndex (fun n => V (e.symm n)) ω) = some z ↔
    countableWinnerIndex (fun n => V (e.symm n)) ω = some (e z)
  cases h : countableWinnerIndex (fun n => V (e.symm n)) ω with
  | none => simp
  | some n =>
      simp only [Option.map_some, Option.some.injEq]
      constructor
      · intro hn
        have h' := congrArg e hn
        simpa using h'
      · intro hn
        have h' := congrArg e.symm hn
        simpa using h'

/-- The unique strict winner exists almost surely for an infinite countable
family. This transports the uniqueness proof through the source's bijective
listing, so no index is repeated or omitted. -/
theorem indexedStrictWinner_exists_ae_of_infinite_countable
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ indexedStrictWinnerEvent V z := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hUnique := countable_strict_winner_exists_ae P ratesNat VNat (by
    exact fun n => hRates (e.symm n)) (by
    exact (e.symm.summable_iff).mpr hRatesSummable) (fun n => hLaw (e.symm n))
    (fun n => hMeas (e.symm n)) (hIndep.precomp e.symm.injective)
  filter_upwards [hUnique] with ω hω
  rcases hω with ⟨n, hn⟩
  refine ⟨e.symm n, ?_, ?_⟩
  · change ∀ z', z' ≠ e.symm n → V (e.symm n) ω < V z' ω
    intro z' hz'
    let m := e z'
    have hmne : m ≠ n := by
      intro hm
      apply hz'
      simpa [m] using congrArg e.symm hm
    simpa [VNat, m] using hn m hmne
  · intro z' hz'
    by_contra hne
    let m := e z'
    have hmne : m ≠ n := by
      intro hm
      apply hne
      simpa [m] using congrArg e.symm hm
    have h₁ : V (e.symm n) ω < V z' ω := by
      simpa [VNat, m] using hn m (by simpa [m] using hmne)
    have h₂ : V z' ω < V (e.symm n) ω := hz' (e.symm n) (Ne.symm hne)
    exact (lt_asymm h₁ h₂)

/-- For an infinite countable family, the ENNReal infimum is attained at the
unique strict winner almost surely, matching the source's definition of `Z`. -/
theorem indexedClockMinimumENNReal_attained_ae_of_infinite_countable
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    ∀ᵐ ω ∂P, ∃! z, ω ∈ indexedStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω) := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hRatesNat : ∀ n, 0 < ratesNat n := fun n => hRates (e.symm n)
  have hSummableNat : Summable ratesNat := (e.symm.summable_iff).mpr hRatesSummable
  have hLawNat : ∀ n, HasLaw (VNat n) (expMeasure (ratesNat n)) P :=
    fun n => hLaw (e.symm n)
  have hMeasNat : ∀ n, Measurable (VNat n) := fun n => hMeas (e.symm n)
  have hIndepNat : iIndepFun VNat P := hIndep.precomp e.symm.injective
  filter_upwards [countableClockMinimumENNReal_attained_ae P ratesNat VNat
    hRatesNat hSummableNat hLawNat hMeasNat hIndepNat] with ω hω
  rcases hω with ⟨n, hn, hnUnique⟩
  refine ⟨e.symm n, ?_, ?_⟩
  · constructor
    · change ∀ z', z' ≠ e.symm n → V (e.symm n) ω < V z' ω
      intro z' hz'
      have hmne : e z' ≠ n := by
        intro heq
        apply hz'
        simpa using congrArg e.symm heq
      simpa [VNat] using hn.1 (e z') hmne
    · calc
        indexedClockMinimumENNReal V ω = countableClockMinimumENNReal VNat ω :=
          indexedClockMinimumENNReal_eq_of_equiv e.symm V ω
        _ = ENNReal.ofReal (VNat n ω) := hn.2
        _ = ENNReal.ofReal (V (e.symm n) ω) := rfl
  · intro z' hz'
    by_contra hne
    let m := e z'
    have hmne : m ≠ n := by
      intro heq
      apply hne
      simpa [m] using congrArg e.symm heq
    have hStrictNat : ω ∈ countableStrictWinnerEvent VNat m ∧
        countableClockMinimumENNReal VNat ω = ENNReal.ofReal (VNat m ω) := by
      constructor
      · change ∀ j, j ≠ m → VNat m ω < VNat j ω
        intro j hj
        have hzj : e.symm j ≠ z' := by
          intro heq
          apply hj
          simpa [m] using congrArg e heq
        simpa [VNat, m] using hz'.1 (e.symm j) hzj
      · calc
          countableClockMinimumENNReal VNat ω = indexedClockMinimumENNReal V ω :=
            (indexedClockMinimumENNReal_eq_of_equiv e.symm V ω).symm
          _ = ENNReal.ofReal (V z' ω) := hz'.2
          _ = ENNReal.ofReal (VNat m ω) := by simp [VNat, m]
    have heq := hnUnique m hStrictNat
    exact hmne heq

/-- The probability that a specified clock is the unique winner equals its
rate divided by the sum of all rates, after reindexing. -/
theorem indexedClockWinnerIndex_atom_probability
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) :
    P {ω | indexedClockWinnerIndex V ω = some z} =
      ENNReal.ofReal (rates z / ∑' z', rates z') := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hRatesNat : ∀ n, 0 < ratesNat n := fun n => hRates (e.symm n)
  have hSummableNat : Summable ratesNat := (e.symm.summable_iff).mpr hRatesSummable
  have hLawNat : ∀ n, HasLaw (VNat n) (expMeasure (ratesNat n)) P :=
    fun n => hLaw (e.symm n)
  have hMeasNat : ∀ n, Measurable (VNat n) := fun n => hMeas (e.symm n)
  have hIndepNat : iIndepFun VNat P := hIndep.precomp e.symm.injective
  have hTotal : (∑' n, ratesNat n) = ∑' z', rates z' := e.symm.tsum_eq rates
  have hEvent : {ω | indexedClockWinnerIndex V ω = some z} =
      {ω | countableWinnerIndex VNat ω = some (e z)} := by
    ext ω
    exact indexedClockWinnerIndex_eq_some_iff V ω z
  rw [hEvent]
  simpa [ratesNat, hTotal] using
    countableWinnerIndex_atom_probability P ratesNat VNat hRatesNat hSummableNat
      hLawNat hMeasNat hIndepNat (e z)

/-- The probability that the infimum equals a specified clock is its
normalized rate. Almost-sure uniqueness of the strict winner makes this event
equal to the winning-index event. -/
theorem indexedClockMinimum_eq_clock_probability
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) (z : E) :
    P {ω | indexedClockMinimumReal V ω = V z ω} =
      ENNReal.ofReal (rates z / ∑' z', rates z') := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hRatesNat : ∀ n, 0 < ratesNat n := fun n => hRates (e.symm n)
  have hSummableNat : Summable ratesNat := (e.symm.summable_iff).mpr hRatesSummable
  have hLawNat : ∀ n, HasLaw (VNat n) (expMeasure (ratesNat n)) P :=
    fun n => hLaw (e.symm n)
  have hMeasNat : ∀ n, Measurable (VNat n) := fun n => hMeas (e.symm n)
  have hIndepNat : iIndepFun VNat P := hIndep.precomp e.symm.injective
  have hMin : indexedClockMinimumReal V = countableClockMinimumReal VNat := by
    funext ω
    unfold indexedClockMinimumReal countableClockMinimumReal
    rw [indexedClockMinimumENNReal_eq_of_equiv e.symm V ω]
  have hUnique := countableClockMinimumENNReal_attained_ae P ratesNat VNat
    hRatesNat hSummableNat hLawNat hMeasNat hIndepNat
  have hNonneg := countable_clocks_all_nonnegative_ae P ratesNat VNat hLawNat
  have hEvents : {ω | indexedClockMinimumReal V ω = V z ω} =ᵐ[P]
      {ω | indexedClockWinnerIndex V ω = some z} := by
    filter_upwards [hUnique, hNonneg] with ω hU hN
    rcases hU with ⟨n, hn, hnUnique⟩
    have hMinN : indexedClockMinimumReal V ω = VNat n ω := by
      rw [hMin]
      change (countableClockMinimumENNReal VNat ω).toReal = VNat n ω
      rw [hn.2]
      exact ENNReal.toReal_ofReal (hN n)
    have hIndexEquiv := indexedClockWinnerIndex_eq_some_iff V ω z
    apply propext
    constructor
    · intro hMinEq
      have hValue : VNat n ω = V z ω := hMinN.symm.trans hMinEq
      have heq : e z = n := by
        by_contra hne
        have hlt := hn.1 (e z) hne
        have hValues : VNat n ω = VNat (e z) ω := by
          calc
            VNat n ω = V z ω := hValue
            _ = VNat (e z) ω := by simp [VNat]
        rw [hValues] at hlt
        exact (lt_irrefl _) hlt
      apply hIndexEquiv.mpr
      have hSeqWinner := (countableWinnerIndex_eq_some_iff VNat ω n).2 hn.1
      simpa [VNat, e, heq] using hSeqWinner
    · intro hWinner
      have hSeqWinner := hIndexEquiv.mp hWinner
      have hAtZ := (countableWinnerIndex_eq_some_iff VNat ω (e z)).1 hSeqWinner
      have heq : e z = n := countableStrictWinner_unique VNat ω (e z) n hAtZ hn.1
      calc
        indexedClockMinimumReal V ω = VNat n ω := hMinN
        _ = V z ω := by simpa [VNat] using congrArg (fun i => VNat i ω) heq.symm
  calc
    P {ω | indexedClockMinimumReal V ω = V z ω} =
        P {ω | indexedClockWinnerIndex V ω = some z} := measure_congr hEvents
    _ = ENNReal.ofReal (rates z / ∑' z', rates z') :=
      indexedClockWinnerIndex_atom_probability P rates V hRates hRatesSummable
        hLaw hMeas hIndep z

/-- Independence of the minimum and the selected clock index is preserved by
the same bijective reindexing. The index type carries its discrete measurable
structure, as in the course's countable state space. -/
theorem indexedClockMinimumReal_indep_winnerIndex
    {E Ω : Type*} [Countable E] [Infinite E] [MeasurableSpace (Option E)]
    [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hRatesSummable : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    indexedClockMinimumReal V ⟂ᵢ[P] indexedClockWinnerIndex V := by
  let e := infiniteCountableIndexEquivNat E
  let VNat : ℕ → Ω → ℝ := fun n => V (e.symm n)
  let ratesNat : ℕ → ℝ := fun n => rates (e.symm n)
  have hRatesNat : ∀ n, 0 < ratesNat n := fun n => hRates (e.symm n)
  have hSummableNat : Summable ratesNat := (e.symm.summable_iff).mpr hRatesSummable
  have hLawNat : ∀ n, HasLaw (VNat n) (expMeasure (ratesNat n)) P :=
    fun n => hLaw (e.symm n)
  have hMeasNat : ∀ n, Measurable (VNat n) := fun n => hMeas (e.symm n)
  have hIndepNat : iIndepFun VNat P := hIndep.precomp e.symm.injective
  have hMin : indexedClockMinimumReal V = countableClockMinimumReal VNat := by
    funext ω
    unfold indexedClockMinimumReal countableClockMinimumReal
    rw [indexedClockMinimumENNReal_eq_of_equiv e.symm V ω]
  have hIndexMap : Measurable (Option.map e.symm) := Measurable.of_discrete
  have hSeq := countableClockMinimumReal_indep_winnerIndex P ratesNat VNat
    hRatesNat hSummableNat hLawNat hMeasNat hIndepNat
  have hMapped := hSeq.comp measurable_id hIndexMap
  rw [hMin]
  change countableClockMinimumReal VNat ⟂ᵢ[P]
    (fun ω => Option.map e.symm (countableWinnerIndex VNat ω))
  exact hMapped


end ProSto.Poisson
