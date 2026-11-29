import ProSto.Poisson.CountableExponentialClockFiniteIndex

/-! Corrected nonempty-index version of `exp-compet`, ch-poisson.tex:1826–1867.
The printed source omits nonemptiness. This module explicitly states the
necessary restriction and does not modify the frozen source. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

theorem infiniteIndexedClockWinner_eq_some_iff_strict
    {E Ω : Type*} [Countable E] [Infinite E]
    (V : E → Ω → ℝ) (ω : Ω) (z : E) :
    indexedClockWinnerIndex V ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z := by
  let e := infiniteCountableIndexEquivNat E
  rw [indexedClockWinnerIndex_eq_some_iff, countableWinnerIndex_eq_some_iff]
  change (∀ n, n ≠ e z → V (e.symm (e z)) ω < V (e.symm n) ω) ↔
    ∀ z', z' ≠ z → V z ω < V z' ω
  simp only [Equiv.symm_apply_apply]
  constructor
  · intro h z' hz'
    simpa using h (e z') (e.injective.ne hz')
  · intro h n hn
    exact h (e.symm n) (by intro hh; apply hn; simpa using congrArg e hh)

/-- A winner selector characterized by strict inequalities is measurable for
any countable index, including the exceptional `none` value. -/
theorem measurable_clockWinner_of_strict_characterization
    {E Ω : Type*} [Countable E] [MeasurableSpace Ω]
    [MeasurableSpace (Option E)] [DiscreteMeasurableSpace (Option E)]
    (V : E → Ω → ℝ) (hV : ∀ z, Measurable (V z)) (W : Ω → Option E)
    (hW : ∀ ω z, W ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z) : Measurable W := by
  classical
  have hStrict (z : E) : MeasurableSet (indexedStrictWinnerEvent V z) := by
    change MeasurableSet {ω | ∀ z', z' ≠ z → V z ω < V z' ω}
    convert (MeasurableSet.iInter fun z' : E => MeasurableSet.iInter fun _ : z' ≠ z =>
      measurableSet_lt (hV z) (hV z')) using 1
    ext ω
    simp
  have hSome (z : E) : MeasurableSet (W ⁻¹' {some z}) := by
    convert hStrict z using 1
    ext ω
    exact hW ω z
  have hAtom (a : Option E) : MeasurableSet (W ⁻¹' {a}) := by
    cases a with
    | some z => exact hSome z
    | none =>
      have heq : W ⁻¹' {none} = (⋃ z, W ⁻¹' {some z})ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
        cases W ω <;> simp
      rw [heq]
      exact (MeasurableSet.iUnion hSome).compl
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  intro s _
  change MeasurableSet (W ⁻¹' s)
  have heq : W ⁻¹' s = ⋃ a ∈ s, W ⁻¹' {a} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.biUnion (to_countable s) fun a _ => hAtom a

/-- All minimum/winner conclusions for an arbitrary nonempty countable E.
The restriction is explicit because the source's empty case is false. -/
theorem exponentialCompetition_countable_nonempty
    {E Ω : Type*} [Countable E] [Nonempty E] [MeasurableSpace Ω]
    [MeasurableSpace (Option E)] [DiscreteMeasurableSpace (Option E)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : E → ℝ) (V : E → Ω → ℝ)
    (hRates : ∀ z, 0 < rates z) (hSum : Summable rates)
    (hLaw : ∀ z, HasLaw (V z) (expMeasure (rates z)) P)
    (hMeas : ∀ z, Measurable (V z)) (hIndep : iIndepFun V P) :
    HasLaw (indexedClockMinimumReal V) (expMeasure (∑' z, rates z)) P ∧
    (∀ z, P {ω | indexedClockMinimumReal V ω = V z ω} =
      ENNReal.ofReal (rates z / ∑' z', rates z')) ∧
    (∀ᵐ ω ∂P, ∃! z, ω ∈ indexedStrictWinnerEvent V z ∧
      indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω)) ∧
    (∃ W : Ω → Option E, Measurable W ∧
      (∀ ω z, W ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z) ∧
      (∀ᵐ ω ∂P, W ω ≠ none) ∧ indexedClockMinimumReal V ⟂ᵢ[P] W) := by
  classical
  have hFinish (W : Ω → Option E)
      (hW : ∀ ω z, W ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z)
      (hAtt : ∀ᵐ ω ∂P, ∃! z, ω ∈ indexedStrictWinnerEvent V z ∧
        indexedClockMinimumENNReal V ω = ENNReal.ofReal (V z ω))
      (hI : indexedClockMinimumReal V ⟂ᵢ[P] W) :
      ∃ W : Ω → Option E, Measurable W ∧
        (∀ ω z, W ω = some z ↔ ω ∈ indexedStrictWinnerEvent V z) ∧
        (∀ᵐ ω ∂P, W ω ≠ none) ∧ indexedClockMinimumReal V ⟂ᵢ[P] W := by
    refine ⟨W, measurable_clockWinner_of_strict_characterization V hMeas W hW, hW, ?_, hI⟩
    filter_upwards [hAtt] with ω hω
    obtain ⟨z, hz, _⟩ := hω
    rw [(hW ω z).mpr hz.1]
    simp
  cases finite_or_infinite E with
  | inl hFinite =>
    let : Finite E := hFinite
    let : Fintype E := Fintype.ofFinite E
    have hAtt := finite_indexedClockMinimumENNReal_attained_ae P rates V hRates hLaw hMeas hIndep
    refine ⟨?_, ?_, hAtt, ?_⟩
    · simpa only [tsum_fintype] using
        finite_indexedClockMinimumReal_hasLaw P rates V hRates hLaw hMeas hIndep
    · intro z
      simpa only [tsum_fintype] using
        finite_indexedClockMinimum_eq_clock_probability P rates V hRates hLaw hMeas hIndep z
    · exact hFinish (finiteIndexedClockWinnerIndex V)
        (finiteIndexedClockWinnerIndex_eq_some_iff V) hAtt
        (finite_indexedClockMinimum_indep_winnerIndex P rates V hRates hLaw hMeas hIndep)
  | inr hInfinite =>
    let : Infinite E := hInfinite
    have hAtt := indexedClockMinimumENNReal_attained_ae_of_infinite_countable
      P rates V hRates hSum hLaw hMeas hIndep
    refine ⟨indexedClockMinimumReal_hasLaw_of_infinite_countable P rates V hRates hSum hLaw hMeas hIndep,
      indexedClockMinimum_eq_clock_probability P rates V hRates hSum hLaw hMeas hIndep, hAtt, ?_⟩
    exact hFinish (indexedClockWinnerIndex V) (infiniteIndexedClockWinner_eq_some_iff_strict V)
      hAtt (indexedClockMinimumReal_indep_winnerIndex P rates V hRates hSum hLaw hMeas hIndep)

/-- No empty-index family can have a winning element, regardless of rates. -/
theorem empty_clock_index_has_no_winner : ¬ ∃ _z : PEmpty, True := by
  rintro ⟨z, _⟩
  exact z.elim

end ProSto.Poisson
