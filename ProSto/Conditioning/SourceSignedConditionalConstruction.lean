import ProSto.Conditioning.SourcePositiveConditionalTruncation

/-!
# Finite mean and signed-parts extension of the source construction

Source: `ch-conditionnement.tex:359–386`. Finite positive mean makes the
constructed extended candidate finite AE and its real representative
integrable. For a real integrable X the source construction is exactly the
difference of the candidates for X⁺ and X⁻. Only an ambient measurable
representative is chosen when Integrable supplies AE measurability; the
original X event tests are recovered through its AE equality.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Conditioning

/-- Finite mean of X implies finite mean, AE finiteness and integrability
of the positive candidate, by its already proved source event tests. -/
theorem sourcePositiveCandidate_finite_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (hFinite : (∫⁻ ω, X ω ∂μ) < ∞) :
    (∀ᵐ ω ∂μ, sourcePositiveConditionalCandidate μ B hB X hX ω < ∞) ∧
      Integrable (fun ω => (sourcePositiveConditionalCandidate μ B hB X hX ω).toReal) μ := by
  let : MeasurableSpace Ω := mΩ
  have hMeas : Measurable[mΩ] (sourcePositiveConditionalCandidate μ B hB X hX) :=
    (sourcePositiveCandidate_measurable μ B hB X hX).mono hB le_rfl
  have hIntEq : (∫⁻ ω, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ) =
      ∫⁻ ω, X ω ∂μ := by
    simpa using sourcePositiveCandidate_setLIntegral_eq μ B hB X hX Set.univ MeasurableSet.univ
  have hInt : (∫⁻ ω, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ) ≠ ∞ := by
    rw [hIntEq]
    exact hFinite.ne
  exact ⟨ae_lt_top hMeas hInt, integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable hInt⟩

/-- Real positive-part event tests obtained from the constructed extended
candidate; all finiteness is derived from integrability of f. -/
theorem sourcePositiveCandidate_ofReal_real_tests
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (f : Ω → ℝ)
    (hf : Measurable[mΩ] f) (hInt : Integrable f μ) :
    Integrable (fun ω => (sourcePositiveConditionalCandidate μ B hB
      (fun ω => ENNReal.ofReal (f ω)) (ENNReal.measurable_ofReal.comp hf) ω).toReal) μ ∧
    ∀ A : Set Ω, MeasurableSet[B] A →
      (∫ ω in A, (sourcePositiveConditionalCandidate μ B hB
        (fun ω => ENNReal.ofReal (f ω)) (ENNReal.measurable_ofReal.comp hf) ω).toReal ∂μ) =
      ∫ ω in A, max (f ω) 0 ∂μ := by
  let : MeasurableSpace Ω := mΩ
  let X : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (f ω)
  have hX : Measurable[mΩ] X := ENNReal.measurable_ofReal.comp hf
  have hFinite : (∫⁻ ω, X ω ∂μ) < ∞ :=
    lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm (μ := μ) f) (hasFiniteIntegral_iff_enorm.mp hInt.2)
  obtain ⟨hYFinite, hYInt⟩ := sourcePositiveCandidate_finite_mean μ B hB X hX hFinite
  have hYMeas : Measurable[mΩ] (sourcePositiveConditionalCandidate μ B hB X hX) :=
    (sourcePositiveCandidate_measurable μ B hB X hX).mono hB le_rfl
  refine ⟨hYInt, ?_⟩
  intro A hA
  have hEq := sourcePositiveCandidate_setLIntegral_eq μ B hB X hX A hA
  calc
    (∫ ω in A, (sourcePositiveConditionalCandidate μ B hB X hX ω).toReal ∂μ) =
        (∫⁻ ω in A, sourcePositiveConditionalCandidate μ B hB X hX ω ∂μ).toReal :=
      integral_toReal hYMeas.aemeasurable.restrict (ae_restrict_of_ae hYFinite)
    _ = (∫⁻ ω in A, X ω ∂μ).toReal := congrArg ENNReal.toReal hEq
    _ = ∫ ω in A, max (f ω) 0 ∂μ := by
      have h : (∫ ω in A, (X ω).toReal ∂μ) = (∫⁻ ω in A, X ω ∂μ).toReal :=
        integral_toReal hX.aemeasurable.restrict
        (Filter.Eventually.of_forall fun ω => ENNReal.ofReal_lt_top)
      simpa only [X, ENNReal.toReal_ofReal'] using h.symm

/-- The source signed candidate X⁺−X⁻ built from positive projected
truncations, without the general Mathlib conditional expectation. -/
noncomputable def sourceSignedConditionalCandidate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) : Ω → ℝ :=
  let f := hX.aestronglyMeasurable.mk X
  let hf : Measurable[mΩ] f := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  fun ω => (sourcePositiveConditionalCandidate μ B hB (fun ω => ENNReal.ofReal (f ω))
      (ENNReal.measurable_ofReal.comp hf) ω).toReal -
    (sourcePositiveConditionalCandidate μ B hB (fun ω => ENNReal.ofReal (-f ω))
      (ENNReal.measurable_ofReal.comp hf.neg) ω).toReal

/-- Exact B-measurability, integrability and event approximation of the
explicit signed-parts candidate. No target conditional identity is assumed. -/
theorem sourceSignedCandidate_properties
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    Measurable[B] (sourceSignedConditionalCandidate μ B hB X hX) ∧
      Integrable (sourceSignedConditionalCandidate μ B hB X hX) μ ∧
      ∀ A : Set Ω, MeasurableSet[B] A →
        (∫ ω in A, sourceSignedConditionalCandidate μ B hB X hX ω ∂μ) = ∫ ω in A, X ω ∂μ := by
  let : MeasurableSpace Ω := mΩ
  let f := hX.aestronglyMeasurable.mk X
  have hf : Measurable[mΩ] f := hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hEq : X =ᵐ[μ] f := hX.aestronglyMeasurable.ae_eq_mk
  have hfInt : Integrable f μ := hX.congr hEq
  obtain ⟨hPInt, hPTest⟩ := sourcePositiveCandidate_ofReal_real_tests μ B hB f hf hfInt
  obtain ⟨hNInt, hNTest⟩ := sourcePositiveCandidate_ofReal_real_tests μ B hB (-f) hf.neg hfInt.neg
  have hPMeas := ENNReal.measurable_toReal.comp (sourcePositiveCandidate_measurable μ B hB
    (fun ω => ENNReal.ofReal (f ω)) (ENNReal.measurable_ofReal.comp hf))
  have hNMeas := ENNReal.measurable_toReal.comp (sourcePositiveCandidate_measurable μ B hB
    (fun ω => ENNReal.ofReal (-f ω)) (ENNReal.measurable_ofReal.comp hf.neg))
  refine ⟨hPMeas.sub hNMeas, hPInt.sub hNInt, ?_⟩
  intro A hA
  let P : Ω → ℝ := fun ω => (sourcePositiveConditionalCandidate μ B hB
    (fun ω => ENNReal.ofReal (f ω)) (ENNReal.measurable_ofReal.comp hf) ω).toReal
  let N : Ω → ℝ := fun ω => (sourcePositiveConditionalCandidate μ B hB
    (fun ω => ENNReal.ofReal ((-f) ω)) (ENNReal.measurable_ofReal.comp hf.neg) ω).toReal
  change (∫ ω in A, P ω - N ω ∂μ) = _
  calc
    _ = (∫ ω in A, P ω ∂μ) - ∫ ω in A, N ω ∂μ := integral_sub hPInt.integrableOn hNInt.integrableOn
    _ = (∫ ω in A, max (f ω) 0 ∂μ) - ∫ ω in A, max (-f ω) 0 ∂μ := by
      exact congrArg₂ (fun a b : ℝ => a - b) (hPTest A hA) (hNTest A hA)
    _ = ∫ ω in A, max (f ω) 0 - max (-f ω) 0 ∂μ :=
      (integral_sub hfInt.pos_part.integrableOn hfInt.neg.pos_part.integrableOn).symm
    _ = ∫ ω in A, X ω ∂μ := by
      calc
        (∫ ω in A, max (f ω) 0 - max (-f ω) 0 ∂μ) = ∫ ω in A, f ω ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          by_cases h : 0 ≤ f ω
          · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
          · have h' : f ω ≤ 0 := (lt_of_not_ge h).le
            simp [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
        _ = ∫ ω in A, X ω ∂μ := by
          apply setIntegral_congr_ae (hB A hA)
          filter_upwards [hEq] with ω hω _ using hω.symm

end ProSto.Conditioning
