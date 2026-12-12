import ProSto.Conditioning.DiscreteObservationConditionalExpectationBridge
import ProSto.Conditioning.SourceDoobFactorizationGivenVariable

/-! Source occurrence `ch-conditionnement.tex:claim-714-132`, lines 714–728.

The theorem gives the source discrete conditional-expectation formula as a
countable sum of atom averages, factored through the actual observation. It
also identifies its value at every positive-mass observation value with the
normalized integral on that fiber. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The normalized integral of an integrable observation on one fiber, with
zero assigned to null fibers. -/
noncomputable def sourceDiscreteObservationFiberAverage
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Ω → ℝ) (y : ℝ) : ℝ :=
  if 0 < P {ω | Y ω = y} then
    (∫ ω in {ω | Y ω = y}, X ω ∂P) / P.real {ω | Y ω = y}
  else 0

/-- The conditional-expectation function written as a sum over the actual
countable range of the observation. -/
noncomputable def sourceDiscreteObservationFiberAverageSum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y X : Ω → ℝ) (y : ℝ) : ℝ :=
  ∑' z : Set.range Y,
    if (z : ℝ) = y then sourceDiscreteObservationFiberAverage P Y X z else 0

/-- A countably-valued observation has positive-mass fibers for almost every
value under its pushforward law. -/
theorem source_discreteObservation_fiber_positive_ae
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable) :
    ∀ᵐ y ∂P.map Y, 0 < P {ω | Y ω = y} := by
  let Z : Set ℝ := {y | y ∈ Set.range Y ∧ P {ω | Y ω = y} = 0}
  have hZcount : Z.Countable := hCount.mono (by
    rintro y ⟨hy, _⟩
    exact hy)
  have hZmeas : MeasurableSet Z := hZcount.measurableSet
  have hPreimage : Y ⁻¹' Z = ⋃ z : Z, {ω | Y ω = z.1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Z]
    constructor
    · rintro ⟨hrange, hzero⟩
      exact ⟨⟨Y ω, hrange, hzero⟩, rfl⟩
    · rintro ⟨z, hzy⟩
      change Y ω = z.1 at hzy
      rw [hzy]
      exact z.property
  have hPreimageNull : P (Y ⁻¹' Z) = 0 := by
    rw [hPreimage]
    let : Countable Z := hZcount.to_subtype
    apply measure_iUnion_null
    intro z
    exact z.property.2
  have hMapNull : (P.map Y) Z = 0 := by
    rw [Measure.map_apply hY hZmeas]
    exact hPreimageNull
  have hNotZ : ∀ᵐ y ∂P.map Y, y ∉ Z := by
    rw [ae_iff]
    simpa using hMapNull
  have hRange : ∀ᵐ y ∂P.map Y, y ∈ Set.range Y :=
    ae_map_mem_range hCount.measurableSet hY.aemeasurable
  filter_upwards [hNotZ, hRange] with y hyZ hyRange
  by_contra hyPos
  have hyZero : P {ω | Y ω = y} = 0 :=
    le_antisymm (le_of_not_gt hyPos) bot_le
  exact hyZ ⟨hyRange, hyZero⟩

/-- At a positive-mass value, the sum over the observation range has exactly
one nonzero term, namely its normalized fiber integral. -/
theorem source_discreteObservation_fiberAverageSum_eq
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y X : Ω → ℝ) (hCount : (Set.range Y).Countable)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    sourceDiscreteObservationFiberAverageSum P Y X y =
      sourceDiscreteObservationFiberAverage P Y X y := by
  classical
  let : Countable (Set.range Y) := hCount.to_subtype
  have hyRange : y ∈ Set.range Y := by
    by_contra h
    have hFiber : {ω | Y ω = y} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      exact h ⟨ω, hω⟩
    rw [hFiber, measure_empty] at hy
    exact (lt_irrefl 0) hy
  let z : Set.range Y := ⟨y, hyRange⟩
  unfold sourceDiscreteObservationFiberAverageSum
  rw [tsum_eq_single z]
  · simp [z]
  · intro z' hz'
    have hz : (z' : ℝ) ≠ y := by
      intro heq
      apply hz'
      exact Subtype.ext heq
    simp [hz]

/-- For a countably-valued observation and an integrable real input, the
conditional expectation factors through the observation, equals the source
sum of atom averages on every sample point, and has the normalized fiber
average at every positive-mass observation value. -/
theorem source_discreteObservation_conditionalExpectation_formula
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable)
    (X : Ω → ℝ) (hX : Integrable X P) :
    ∃ h : ℝ → ℝ,
      Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) ∧
      Integrable (fun ω => h (Y ω)) P ∧
      (∀ A : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] A →
        ∫ ω in A, h (Y ω) ∂P = ∫ ω in A, X ω ∂P) ∧
      (∀ ω, h (Y ω) = ∑' n,
        discreteAtomAverage P (sourceDiscreteObservationCell Y hCount) X n *
          Set.indicator (sourceDiscreteObservationCell Y hCount n)
            (fun _ : Ω => (1 : ℝ)) ω) ∧
      (∀ y, 0 < P {ω | Y ω = y} →
        h y = (∫ ω in {ω | Y ω = y}, X ω ∂P) / P.real {ω | Y ω = y}) ∧
      (∀ᵐ y ∂P.map Y,
        h y = sourceDiscreteObservationFiberAverageSum P Y X y) := by
  obtain ⟨h, hMeas, hInt, hFactor, hTest⟩ :=
    sourceDiscreteObservation_integrable_conditional_expectation P Y hY hCount X hX
  have hPositive : ∀ y, 0 < P {ω | Y ω = y} →
      h y = (∫ ω in {ω | Y ω = y}, X ω ∂P) / P.real {ω | Y ω = y} := by
    intro y hy
    let A : Set Ω := {ω | Y ω = y}
    have hApos : 0 < P A := by simpa [A] using hy
    have hAposNe : P A ≠ 0 := ne_of_gt hApos
    have hAnonempty : A.Nonempty := by
      by_contra hn
      have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      rw [hAempty, measure_empty] at hApos
      exact (lt_irrefl 0) hApos
    obtain ⟨ω, hω⟩ := hAnonempty
    let n := sourceDiscreteObservationCode Y hCount ω
    let B : ℕ → Set Ω := sourceDiscreteObservationCell Y hCount
    have hCell : B n = A := by
      ext ω'
      change sourceDiscreteObservationCode Y hCount ω' = n ↔ Y ω' = y
      rw [show n = sourceDiscreteObservationCode Y hCount ω from rfl]
      rw [sourceDiscreteObservationCode_eq_iff]
      change Y ω' = Y ω ↔ Y ω' = y
      change Y ω = y at hω
      constructor
      · intro h
        exact h.trans hω
      · intro h
        exact h.trans hω.symm
    have hωB : ω ∈ B n := by
      simp [B, n, sourceDiscreteObservationCell]
    have hAtom := discreteConditionalCandidate_eq_average_on_atom P B X
      (sourceDiscreteObservationCell_pairwise Y hCount) hωB
    have hden : 0 < P.real (B n) := by
      rw [hCell]
      exact ENNReal.toReal_pos hAposNe (measure_ne_top P A)
    have hCandidate : discreteConditionalCandidate P B X ω =
        (∫ z in A, X z ∂P) / P.real A := by
      rw [hAtom]
      rw [discreteAtomAverage, ite_eq_left hden, hCell]
    calc
      h y = h (Y ω) := by rw [hω]
      _ = discreteConditionalCandidate P B X ω := hFactor ω
      _ = (∫ z in A, X z ∂P) / P.real A := hCandidate
      _ = (∫ z in {ω | Y ω = y}, X z ∂P) / P.real {ω | Y ω = y} := by
        simp [A]
  refine ⟨h, hMeas, hInt, hTest, ?_, hPositive, ?_⟩
  · intro ω
    rw [hFactor ω]
    exact discreteConditionalCandidate_eq_tsum P
      (sourceDiscreteObservationCell Y hCount) X
      (sourceDiscreteObservationCell_pairwise Y hCount) ω
  · filter_upwards [source_discreteObservation_fiber_positive_ae P Y hY hCount]
      with y hy
    calc
      h y = sourceDiscreteObservationFiberAverage P Y X y := by
        simpa [sourceDiscreteObservationFiberAverage, hy] using hPositive y hy
      _ = sourceDiscreteObservationFiberAverageSum P Y X y :=
        (source_discreteObservation_fiberAverageSum_eq P Y X hCount y hy).symm

/-- Positive extended-valued counterpart of the source formula. The factor is
Borel on the observation space (Doob factorization), satisfies the lower-
integral event tests on sigma(Y), and has the normalized lower integral on
every positive-mass fiber. This branch includes nonintegrable and infinite
inputs. -/
theorem source_discreteObservation_positive_conditionalExpectation_formula
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    ∃ h : ℝ → ℝ≥0∞, Measurable h ∧
      (∀ ω, h (Y ω) = discretePositiveConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω) ∧
      (∀ A : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] A →
        ∫⁻ ω in A, h (Y ω) ∂P = ∫⁻ ω in A, X ω ∂P) ∧
      (∀ y, 0 < P {ω | Y ω = y} →
        h y = (∫⁻ ω in {ω | Y ω = y}, X ω ∂P) / P {ω | Y ω = y}) := by
  obtain ⟨h₀, hMeas₀, hFactor₀, hTest₀⟩ :=
    sourceDiscreteObservation_positive_conditional_expectation P Y hY hCount X hX
  obtain ⟨h, hMeas, hEq⟩ :=
    source_measurable_doob_factorization Y (fun ω => h₀ (Y ω)) hMeas₀
  have hFactor : ∀ ω, h (Y ω) =
      discretePositiveConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω := by
    intro ω
    have heq := congrFun hEq ω
    simpa [Function.comp_def] using heq.symm.trans (hFactor₀ ω)
  refine ⟨h, hMeas, hFactor, ?_, ?_⟩
  · intro A hA
    have hcomp : (fun ω => h (Y ω)) =
        (fun ω => h₀ (Y ω)) := by
      funext ω
      exact (congrFun hEq ω).symm
    rw [hcomp]
    exact hTest₀ A hA
  · intro y hy
    let A : Set Ω := {ω | Y ω = y}
    have hAne : A.Nonempty := by
      by_contra hn
      have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      change 0 < P A at hy
      rw [he, measure_empty] at hy
      exact (lt_irrefl 0) hy
    obtain ⟨ω, hω⟩ := hAne
    let n := sourceDiscreteObservationCode Y hCount ω
    have hCell : sourceDiscreteObservationCell Y hCount n = A := by
      ext ω'
      change sourceDiscreteObservationCode Y hCount ω' =
        sourceDiscreteObservationCode Y hCount ω ↔ Y ω' = y
      rw [sourceDiscreteObservationCode_eq_iff]
      simpa [A] using (show Y ω' = Y ω ↔ Y ω' = y by rw [hω])
    have hωCell : ω ∈ sourceDiscreteObservationCell Y hCount n := by
      simp [n, sourceDiscreteObservationCell]
    have hCand := discretePositiveConditionalCandidate_eq_average_on_atom P
      (sourceDiscreteObservationCell Y hCount) X
      (sourceDiscreteObservationCell_pairwise Y hCount) hωCell
    have hCand' : discretePositiveConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω =
        (∫⁻ z in A, X z ∂P) / P A := by
      rw [hCand]
      simp [discretePositiveAtomAverage, hCell, A, (ne_of_gt hy)]
    calc
      h y = h (Y ω) := by rw [hω]
      _ = discretePositiveConditionalCandidate P
          (sourceDiscreteObservationCell Y hCount) X ω := hFactor ω
      _ = (∫⁻ z in A, X z ∂P) / P A := hCand'
      _ = (∫⁻ z in {ω | Y ω = y}, X z ∂P) / P {ω | Y ω = y} := by
        rfl

end ProSto.Conditioning
