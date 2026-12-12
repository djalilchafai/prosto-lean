import ProSto.Conditioning.SourceDiscreteObservationSigma
import ProSto.Conditioning.DiscreteConditionalGeneratedSourceTheorem
import ProSto.Conditioning.DiscretePositiveConditionalGeneratedSourceTheorem

/-! Bridge the discrete partition construction for conditional expectation to
an actual countable-valued observation `Y` on the original probability space.
The source claims at ch-conditionnement.tex:73–104. The positive extended and
signed-integrable cases are kept separate, as in the source. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

/-- Factor a function that is constant on fibers of an observation through
that observation, choosing zero outside the actual range. -/
def sourceObservationFactor {Ω : Type*} {α : Type*} [Inhabited α]
    (Y : Ω → ℝ) (C : Ω → α) (y : ℝ) : α :=
  by
    classical
    exact if hy : ∃ ω, Y ω = y then C hy.choose else default

theorem sourceObservationFactor_comp
    {Ω : Type*} {α : Type*} [Inhabited α]
    (Y : Ω → ℝ) (C : Ω → α)
    (hC : ∀ ω ω', Y ω = Y ω' → C ω = C ω') :
    (fun ω => sourceObservationFactor Y C (Y ω)) = C := by
  classical
  funext ω
  let hy : ∃ ω' : Ω, Y ω' = Y ω := ⟨ω, rfl⟩
  unfold sourceObservationFactor
  rw [dite_eq_left hy]
  exact hC _ _ (Classical.choose_spec hy)

/-- The signed-integrable discrete conditional expectation factors through the
actual observation `Y`, is measurable with respect to `sigma(Y)`, and satisfies
the weak event-test identity for every event in `sigma(Y)`. -/
theorem sourceDiscreteObservation_integrable_conditional_expectation
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable)
    (X : Ω → ℝ) (hX : Integrable X P) :
    ∃ h : ℝ → ℝ,
      Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) ∧
      Integrable (fun ω => h (Y ω)) P ∧
      (∀ ω, h (Y ω) = discreteConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω) ∧
      (∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
        ∫ ω in B, h (Y ω) ∂P = ∫ ω in B, X ω ∂P) := by
  let B : ℕ → Set Ω := sourceDiscreteObservationCell Y hCount
  have hsys := sourceDiscreteObservation_probability_system P Y hY hCount
  obtain ⟨hB, hD, hMass, hSigma⟩ := hsys
  obtain ⟨hG, hMeas, hInt, hTest, _, _⟩ :=
    discrete_integrable_conditional_generated_source_theorem P B hB hD hMass X hX
  have hConst : ∀ ω ω', Y ω = Y ω' →
      discreteConditionalCandidate P B X ω = discreteConditionalCandidate P B X ω' := by
    intro ω ω' hEq
    have hCode := (sourceDiscreteObservationCode_eq_iff Y hCount ω ω').2 hEq
    have hω : ω ∈ B (sourceDiscreteObservationCode Y hCount ω) := by
      simp [B, sourceDiscreteObservationCell]
    have hω' : ω' ∈ B (sourceDiscreteObservationCode Y hCount ω) := by
      simpa [B, sourceDiscreteObservationCell, hCode]
    have hiω := (discreteAtomIndex_eq_some_iff B hD ω
      (sourceDiscreteObservationCode Y hCount ω)).2 hω
    have hiω' := (discreteAtomIndex_eq_some_iff B hD ω'
      (sourceDiscreteObservationCode Y hCount ω)).2 hω'
    simp [discreteConditionalCandidate, hiω, hiω']
  let h : ℝ → ℝ := sourceObservationFactor Y (discreteConditionalCandidate P B X)
  have hFactor : (fun ω => h (Y ω)) = discreteConditionalCandidate P B X :=
    sourceObservationFactor_comp Y _ hConst
  have hGenMeas : Measurable[MeasurableSpace.comap Y inferInstance]
      (discreteConditionalCandidate P B X) := by
    rw [hSigma]
    exact hMeas
  have hMeas' : Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) := by
    rw [hFactor]
    exact hGenMeas
  have hInt' : Integrable (fun ω => h (Y ω)) P := by
    rw [hFactor]
    exact hInt
  refine ⟨h, hMeas', hInt', ?_, ?_⟩
  · intro ω
    simpa [B] using congrFun hFactor ω
  · intro A hA
    have hA' : MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A := by
      rwa [← hSigma]
    calc
      ∫ ω in A, h (Y ω) ∂P = ∫ ω in A, discreteConditionalCandidate P B X ω ∂P := by
        rw [hFactor]
      _ = ∫ ω in A, X ω ∂P := hTest A hA'
  

/-- The extended-positive discrete conditional expectation has the same
observation-factor and weak event-test properties, using lower integrals. -/
theorem sourceDiscreteObservation_positive_conditional_expectation
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (hCount : (Set.range Y).Countable)
    (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    ∃ h : ℝ → ℝ≥0∞,
      Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) ∧
      (∀ ω, h (Y ω) = discretePositiveConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω) ∧
      ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap Y inferInstance] B →
        ∫⁻ ω in B, h (Y ω) ∂P = ∫⁻ ω in B, X ω ∂P := by
  let B : ℕ → Set Ω := sourceDiscreteObservationCell Y hCount
  have hsys := sourceDiscreteObservation_probability_system P Y hY hCount
  obtain ⟨hB, hD, hMass, hSigma⟩ := hsys
  obtain ⟨hG, hMeas, hTest, _, _⟩ :=
    discrete_positive_conditional_generated_source_theorem P B hB hD hMass X hX
  have hConst : ∀ ω ω', Y ω = Y ω' →
      discretePositiveConditionalCandidate P B X ω = discretePositiveConditionalCandidate P B X ω' := by
    intro ω ω' hEq
    have hCode := (sourceDiscreteObservationCode_eq_iff Y hCount ω ω').2 hEq
    unfold discretePositiveConditionalCandidate
    apply tsum_congr
    intro n
    by_cases hn : sourceDiscreteObservationCode Y hCount ω = n
    · have hn' : sourceDiscreteObservationCode Y hCount ω' = n := by simpa [hCode] using hn
      simp [B, sourceDiscreteObservationCell, hn, hn']
    · have hn' : sourceDiscreteObservationCode Y hCount ω' ≠ n := by
        simpa [hCode] using hn
      simp [B, sourceDiscreteObservationCell, hn, hn']
  let h : ℝ → ℝ≥0∞ := sourceObservationFactor Y (discretePositiveConditionalCandidate P B X)
  have hFactor : (fun ω => h (Y ω)) = discretePositiveConditionalCandidate P B X :=
    sourceObservationFactor_comp Y _ hConst
  have hGenMeas : Measurable[MeasurableSpace.comap Y inferInstance]
      (discretePositiveConditionalCandidate P B X) := by
    rw [hSigma]
    exact hMeas
  have hMeas' : Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => h (Y ω)) := by
    rw [hFactor]
    exact hGenMeas
  refine ⟨h, hMeas', ?_, ?_⟩
  · intro ω
    simpa [B] using congrFun hFactor ω
  · intro A hA
    have hA' : MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A := by
      rwa [← hSigma]
    calc
      ∫⁻ ω in A, h (Y ω) ∂P = ∫⁻ ω in A, discretePositiveConditionalCandidate P B X ω ∂P := by
        rw [hFactor]
      _ = ∫⁻ ω in A, X ω ∂P := hTest A hA'

/-- The conditional law on a positive observation fiber is the pushforward of
the original-space restriction-and-renormalization measure, and it is a
probability law. -/
theorem sourceDiscreteObservation_conditional_law_probability
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y X : Ω → ℝ) (hY : Measurable Y) (hX : Measurable X)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    IsProbabilityMeasure ((P[| {ω | Y ω = y}]).map X) := by
  let : IsProbabilityMeasure (P[| {ω | Y ω = y}]) :=
    cond_isProbabilityMeasure (ne_of_gt hy)
  infer_instance

/-- The mean of the real conditional law equals the normalized integral over
the conditioning fiber. Integrability is inherited from the original
integrable variable because the conditional measure is absolutely continuous
with respect to the original law. -/
theorem sourceDiscreteObservation_conditional_law_mean_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y X : Ω → ℝ) (hY : Measurable Y) (hX : Measurable X)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) (hXInt : Integrable X P) :
    Integrable (fun x : ℝ => x) ((P[| {ω | Y ω = y}]).map X) ∧
      ∫ x, x ∂((P[| {ω | Y ω = y}]).map X) =
        ((P {ω | Y ω = y})⁻¹).toReal * ∫ ω in {ω | Y ω = y}, X ω ∂P := by
  let A : Set Ω := {ω | Y ω = y}
  have hA : MeasurableSet A := measurableSet_eq_fun hY measurable_const
  have hrestrict : Integrable X (P.restrict A) := hXInt.restrict
  have hcond : Integrable X (P[| A]) := by
    rw [ProbabilityTheory.cond]
    exact hrestrict.smul_measure
      (ENNReal.inv_ne_top.2 (ne_of_gt (by simpa [A] using hy)))
  have hmapInt : Integrable (fun x : ℝ => x) ((P[| A]).map X) := by
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (hX.aemeasurable)).2 hcond
  have hmap : ∫ x, x ∂((P[| A]).map X) = ∫ ω, X ω ∂(P[| A]) := by
    exact integral_map hX.aemeasurable measurable_id.aestronglyMeasurable
  refine ⟨by simpa [A] using hmapInt, ?_⟩
  calc
    ∫ x, x ∂((P[| {ω | Y ω = y}]).map X) =
        ∫ ω, X ω ∂(P[| A]) := by simpa [A] using hmap
    _ = ((P {ω | Y ω = y})⁻¹).toReal * ∫ ω in {ω | Y ω = y}, X ω ∂P := by
      rw [ProbabilityTheory.cond, integral_smul_measure]
      rfl

/-- The factor used for the signed conditional expectation agrees on every
positive-mass observation fiber with the mean of that fiber's conditional
law. The value on null fibers is the default-zero choice in the factorization.
-/
theorem sourceDiscreteObservation_factor_eq_conditional_law_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y X : Ω → ℝ) (hY : Measurable Y) (hX : Measurable X)
    (hCount : (Set.range Y).Countable) (hXInt : Integrable X P) :
    ∃ h : ℝ → ℝ,
      (∀ y, 0 < P {ω | Y ω = y} →
        h y = ∫ x, x ∂((P[| {ω | Y ω = y}]).map X)) := by
  obtain ⟨h, _, _, hFactor, _⟩ :=
    sourceDiscreteObservation_integrable_conditional_expectation
      P Y hY hCount X hXInt
  refine ⟨h, ?_⟩
  intro y hy
  let A : Set Ω := {ω | Y ω = y}
  have hApos : P A ≠ 0 := ne_of_gt hy
  have hAne : A.Nonempty := by
    by_contra hn
    have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he, measure_empty] at hApos
    exact hApos rfl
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
  have hCand := discreteConditionalCandidate_eq_average_on_atom P
    (sourceDiscreteObservationCell Y hCount) X
    (sourceDiscreteObservationCell_pairwise Y hCount) hωCell
  have hden : 0 < P.real (sourceDiscreteObservationCell Y hCount n) := by
    rw [hCell]
    exact ENNReal.toReal_pos hApos (measure_ne_top P A)
  have hCand' : discreteConditionalCandidate P
      (sourceDiscreteObservationCell Y hCount) X ω =
      (∫ z in A, X z ∂P) / P.real A := by
    rw [hCand]
    rw [discreteAtomAverage, ite_eq_left hden, hCell]
  have hMean := sourceDiscreteObservation_conditional_law_mean_integrable
    P Y X hY hX y hy hXInt
  calc
    h y = h (Y ω) := by rw [hω]
    _ = discreteConditionalCandidate P (sourceDiscreteObservationCell Y hCount) X ω :=
      hFactor ω
    _ = (∫ z in A, X z ∂P) / P.real A := hCand'
    _ = ((P A)⁻¹).toReal * ∫ z in A, X z ∂P := by
      rw [div_eq_mul_inv, measureReal_def, ENNReal.toReal_inv]
      ring
    _ = ∫ x, x ∂((P[| A]).map X) := hMean.2.symm
    _ = ∫ x, x ∂((P[| {ω | Y ω = y}]).map X) := by rfl

/-- On a countable-valued real variable, the conditional-law mean is exactly
the singleton-mass sum over its actual range. This is the displayed sum over
possible values, with no zero-mass or off-range terms added. -/
theorem sourceDiscreteObservation_conditional_law_mean_countable_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y X : Ω → ℝ) (hY : Measurable Y) (hX : Measurable X)
    (hXCount : (Set.range X).Countable)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) (hXInt : Integrable X P) :
    ∫ x, x ∂((P[| {ω | Y ω = y}]).map X) =
      ∑' x : Set.range X,
        ((P[| {ω | Y ω = y}]).map X).real {(x : ℝ)} * (x : ℝ) := by
  let ν : Measure ℝ := (P[| {ω | Y ω = y}]).map X
  have hνInt : Integrable (fun x : ℝ => x) ν := by
    simpa [ν] using
      (sourceDiscreteObservation_conditional_law_mean_integrable P Y X hY hX y hy hXInt).1
  have hνsupport : ∀ᵐ z ∂ν, z ∈ Set.range X := by
    simpa [ν] using ae_map_mem_range hXCount.measurableSet hX.aemeasurable
  have hfull : ∫ z, z ∂ν = ∫ z in Set.range X, z ∂ν := by
    calc
      ∫ z, z ∂ν = ∫ z, Set.indicator (Set.range X) (fun z : ℝ => z) z ∂ν :=
        integral_congr_ae (by
          filter_upwards [hνsupport] with z hz
          simp [hz])
      _ = ∫ z in Set.range X, z ∂ν := integral_indicator hXCount.measurableSet
  rw [hfull]
  simpa [smul_eq_mul] using
    (setIntegral_countable (fun z : ℝ => z) hXCount hνInt.integrableOn)

/-- For positive extended-valued observations, the conditional law's
extended mean is the normalized lower integral over the conditioning fiber. -/
theorem sourceDiscreteObservation_conditional_law_mean_positive
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (X : Ω → ℝ≥0∞) (hY : Measurable Y) (hX : Measurable X)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    ∫⁻ x, x ∂((P[| {ω | Y ω = y}]).map X) =
      (P {ω | Y ω = y})⁻¹ * ∫⁻ ω in {ω | Y ω = y}, X ω ∂P := by
  let A : Set Ω := {ω | Y ω = y}
  have hmap : ∫⁻ x, x ∂((P[| A]).map X) = ∫⁻ ω, X ω ∂(P[| A]) := by
    exact lintegral_map measurable_id hX
  calc
    ∫⁻ x, x ∂((P[| {ω | Y ω = y}]).map X) =
        ∫⁻ ω, X ω ∂(P[| A]) := by simpa [A] using hmap
    _ = (P {ω | Y ω = y})⁻¹ * ∫⁻ ω in {ω | Y ω = y}, X ω ∂P := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure]
      rfl

/-- The extended-positive observation factor agrees on every positive-mass
fiber with the lower mean of that fiber's conditional law. Its value outside
the range of `Y` is the default-zero choice of the factorization. -/
theorem sourceDiscreteObservation_positive_factor_eq_conditional_law_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (X : Ω → ℝ≥0∞) (hY : Measurable Y) (hX : Measurable X)
    (hCount : (Set.range Y).Countable) :
    ∃ h : ℝ → ℝ≥0∞,
      (∀ y, 0 < P {ω | Y ω = y} →
        h y = ∫⁻ x, x ∂((P[| {ω | Y ω = y}]).map X)) := by
  obtain ⟨h, _, hFactor, _⟩ :=
    sourceDiscreteObservation_positive_conditional_expectation
      P Y hY hCount X hX
  refine ⟨h, ?_⟩
  intro y hy
  let A : Set Ω := {ω | Y ω = y}
  have hApos : P A ≠ 0 := ne_of_gt hy
  have hAne : A.Nonempty := by
    by_contra hn
    have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [he, measure_empty] at hApos
    exact hApos rfl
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
    simp [discretePositiveAtomAverage, hCell, hApos]
  have hMean := sourceDiscreteObservation_conditional_law_mean_positive
    P Y X hY hX y hy
  calc
    h y = h (Y ω) := by rw [hω]
    _ = discretePositiveConditionalCandidate P
        (sourceDiscreteObservationCell Y hCount) X ω := hFactor ω
    _ = (∫⁻ z in A, X z ∂P) / P A := hCand'
    _ = (P A)⁻¹ * ∫⁻ z in A, X z ∂P := by
      rw [div_eq_mul_inv]
      ac_rfl
    _ = ∫⁻ x, x ∂((P[| A]).map X) := hMean.symm
    _ = ∫⁻ x, x ∂((P[| {ω | Y ω = y}]).map X) := by rfl

/-- For a countable-valued extended-positive variable, the conditional-law
mean is the literal singleton-probability sum over the actual range. -/
theorem sourceDiscreteObservation_conditional_law_mean_positive_countable_sum
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (X : Ω → ℝ≥0∞) (hY : Measurable Y) (hX : Measurable X)
    (hXCount : (Set.range X).Countable)
    (y : ℝ) (hy : 0 < P {ω | Y ω = y}) :
    ∫⁻ x, x ∂((P[| {ω | Y ω = y}]).map X) =
      ∑' x : Set.range X,
        (x : ℝ≥0∞) * ((P[| {ω | Y ω = y}]).map X) {(x : ℝ≥0∞)} := by
  let ν : Measure ℝ≥0∞ := (P[| {ω | Y ω = y}]).map X
  have hνsupport : ∀ᵐ z ∂ν, z ∈ Set.range X := by
    simpa [ν] using ae_map_mem_range hXCount.measurableSet hX.aemeasurable
  have hfull : ∫⁻ z, z ∂ν = ∫⁻ z in Set.range X, z ∂ν := by
    calc
      ∫⁻ z, z ∂ν = ∫⁻ z, Set.indicator (Set.range X) (fun z : ℝ≥0∞ => z) z ∂ν :=
        lintegral_congr_ae (by
          filter_upwards [hνsupport] with z hz
          simp [hz])
      _ = ∫⁻ z in Set.range X, z ∂ν :=
        lintegral_indicator hXCount.measurableSet (fun z : ℝ≥0∞ => z)
  rw [hfull]
  exact lintegral_countable (fun z : ℝ≥0∞ => z) hXCount

end ProSto.Conditioning
