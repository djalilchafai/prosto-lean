import ProSto.Brownian.SourceStrongLawReflection
import ProSto.Brownian.BrownianSourceScalarExistence

/-! The archived English D20 assertion on the domain of the reflection tail. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

private theorem reflection_sup_tail_one_of_nonpositive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (x : ℝ) (hx : x ≤ 0) : P {ω | x ≤ pathSupremum (B := B) 1 ω} = 1 := by
  calc
    _ = P univ := by
      apply measure_congr
      filter_upwards [hB.cont,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
      have h : B 0 ω ≤ pathSupremum (B := B) 1 ω := le_csSup
        (isCompact_Icc.image hc).bddAbove ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
      exact propext ⟨fun _ => mem_univ _, fun _ => hx.trans (hz ▸ h)⟩
    _ = 1 := measure_univ

/-- Every negative threshold makes the left side exactly one and the doubled
Gaussian upper tail strictly greater than one, on the actual Brownian space. -/
theorem english_reflection_tail_negative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (x : ℝ) (hx : x < 0) :
    P {ω | x ≤ pathSupremum (B := B) 1 ω} = 1 ∧ 1 < 2 * P {ω | x ≤ B 1 ω} := by
  refine ⟨reflection_sup_tail_one_of_nonpositive hB x hx.le, ?_⟩
  let E := B 1 ⁻¹' Ioo x 0
  let H := B 1 ⁻¹' Ici 0
  let R := B 1 ⁻¹' Ici x
  have hvol : 0 < (volume : Measure ℝ) (Ioo x 0) :=
    isOpen_Ioo.measure_pos _ (nonempty_Ioo.mpr hx)
  have hgp : 0 < gaussianReal 0 1 (Ioo x 0) := pos_iff_ne_zero.mpr (fun hh =>
    hvol.ne' (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) hh))
  have hz : HasLaw (B 1) (gaussianReal 0 1) P := hB.toIsPreBrownianReal.hasLaw_eval 1
  have he : 0 < P.real E := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    change P (B 1 ⁻¹' Ioo x 0) ≠ 0
    exact (hz.measure_eq (show MeasurableSet (Ioo x 0) from measurableSet_Ioo)).trans_ne hgp.ne'
  have hd : Disjoint E H := disjoint_left.mpr fun ω h₁ h₂ => h₁.2.not_ge h₂
  have hsubset : E ∪ H ⊆ R := by
    rintro ω (h|h)
    · exact h.1.le
    · exact hx.le.trans h
  have hmass := measureReal_mono (μ := P) hsubset
  rw [measureReal_union hd (measurableSet_Ici.preimage (hm 1))] at hmass
  have h0 := (reflection_unit_oscillation_tail hB hm 0 0 le_rfl).2.2.2.1
  rw [reflection_sup_tail_one_of_nonpositive hB 0 le_rfl] at h0
  have hhalf := congrArg ENNReal.toReal h0
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hhalf
  change 1 = 2 * P.real H at hhalf
  apply (ENNReal.toReal_lt_toReal (by norm_num) (by finiteness)).mp
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change 1 < 2 * P.real R
  linarith

/-- The exact domain of the unit-time reflection identity, including zero. -/
theorem english_reflection_tail_iff_nonnegative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (x : ℝ) :
    P {ω | x ≤ pathSupremum (B := B) 1 ω} = 2 * P {ω | x ≤ B 1 ω} ↔ 0 ≤ x := by
  refine ⟨fun h => ?_, fun hx => (reflection_unit_oscillation_tail hB hm 0 x hx).2.2.2.1⟩
  by_contra! hx
  obtain ⟨hl,hr⟩ := english_reflection_tail_negative hB hm x hx
  exact hr.ne (hl.symm.trans h)

/-- A concrete counterexample to the archived universal, using the constructed
Brownian process at x = −1. -/
theorem english_reflection_tail_archived_counterexample :
    let P := preBrownianNormalProduct
    let B := brownianSourceScalarModel
    P {ω | -1 ≤ pathSupremum (B := B) 1 ω} = 1 ∧ 1 < 2 * P {ω | -1 ≤ B 1 ω} ∧
    ¬ (∀ x : ℝ, P {ω | x ≤ pathSupremum (B := B) 1 ω} = 2 * P {ω | x ≤ B 1 ω}) := by
  obtain ⟨hl,hr⟩ := english_reflection_tail_negative brownianSourceScalarModel_isBrownian
    brownianSourceScalarModel_measurable (-1) (by norm_num)
  exact ⟨hl,hr,fun h => hr.ne (hl.symm.trans (h (-1)))⟩

end ProSto.Brownian
