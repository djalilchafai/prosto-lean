import ProSto.Conditioning.BernoulliLawRawSigmaReadingBoundary

/-! An ambient-measurable actual binary representative on the SAME original
space, derived from AE measurability and binary support. The event uses an
actual measurable version; the raw one-fiber of a law-only observation is
not silently assumed ambient measurable. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceAEBinary_ambient_indicator {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hY : AEMeasurable Y P)
    (hBinary : ∀ᵐ ω ∂P, Y ω=0 ∨ Y ω=1) :
    ∃ B : Set Ω, MeasurableSet B ∧ Measurable (sourceBernoulliObservation B) ∧
      Y =ᵐ[P] sourceBernoulliObservation B := by
  let Z := hY.mk Y
  let B : Set Ω := Z ⁻¹' {1}
  have hZ : Measurable Z := hY.measurable_mk
  have hB : MeasurableSet B := hZ (measurableSet_singleton 1)
  refine ⟨B,hB,measurable_const.indicator hB,?_⟩
  filter_upwards [hY.ae_eq_mk,hBinary] with ω he hb
  change Y ω=sourceBernoulliObservation B ω
  have hz : Y ω=Z ω := he
  rcases hb with hb|hb
  · have hzb : Z ω=0 := hz.symm.trans hb
    simp [sourceBernoulliObservation,B,hzb,hb]
  · have hzb : Z ω=1 := hz.symm.trans hb
    simp [sourceBernoulliObservation,B,hzb,hb]

 theorem sourceBernoulli_hasLaw_ambient_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (p : unitInterval)
    (hY : HasLaw Y (bernoulliMeasure (0 : ℝ) 1 p) P) :
    ∃ B : Set Ω, MeasurableSet B ∧ Measurable (sourceBernoulliObservation B) ∧
      Y =ᵐ[P] sourceBernoulliObservation B ∧
      HasLaw (sourceBernoulliObservation B) (bernoulliMeasure (0 : ℝ) 1 p) P ∧
      P B=((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ≥0∞) ∧
      P Bᶜ=((unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞) := by
  classical
  obtain ⟨B,hB,hObs,he⟩ := sourceAEBinary_ambient_indicator P Y hY.aemeasurable
    (sourceBernoulli_hasLaw_ae_binary p hY)
  have hLaw := hY.congr he.symm
  have he1 : {ω | sourceBernoulliObservation B ω=1}=B := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [sourceBernoulliObservation,hω]
  have he0 : {ω | sourceBernoulliObservation B ω=0}=Bᶜ := by
    ext ω
    by_cases hω : ω ∈ B <;> simp [sourceBernoulliObservation,hω]
  have hP1 := hLaw.measure_eq (p := fun x : ℝ => x=1) (measurableSet_singleton 1)
  have hP0 := hLaw.measure_eq (p := fun x : ℝ => x=0) (measurableSet_singleton 0)
  rw [he1,bernoulliMeasure_apply p (by measurability)] at hP1
  rw [he0,bernoulliMeasure_apply p (by measurability)] at hP0
  exact ⟨B,hB,hObs,he,hLaw,by simpa using hP1,by simpa using hP0⟩

end ProSto.Conditioning
