import ProSto.Conditioning.SourceJointDensityConditionalMeanComposition
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-734-134`, lines 734–773.
The remaining analytic identity is tested against every Borel event in the
conditioning coordinate. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

private theorem sourceJointDensityFirstMoment_mul_marginal_toReal_ae
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hFirst : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f)) :
    ∀ᵐ y ∂volume,
      (sourceJointDensitySecondMarginal f y).toReal *
        sourceJointDensityConditionalMeanValue f y =
          sourceJointDensityFirstMoment f y := by
  let m := sourceJointDensitySecondMarginal f
  let h := sourceJointDensityConditionalMeanValue f
  let n := sourceJointDensityFirstMoment f
  have hm : Measurable m := sourceJointDensitySecondMarginal_measurable f hf
  have hrowIdentity : ∀ᵐ y ∂volume.withDensity m,
      (m y).toReal * h y = n y := by
    filter_upwards
      [sourceJointDensityConditionalMeanValue_eq_conditionalRowMean_ae f hf hFirst,
        sourceJointDensitySecondMarginal_pos_and_lt_top_ae_under_marginal f hf,
        sourceJointDensityConditionalRow_integrable_ae f hf hFirst]
      with y hyMean hyM hyRow
    have hrow := sourceJointDensityConditionalRow_mean f hf y hyM.1 hyM.2 hyRow
    change (m y).toReal * sourceJointDensityConditionalMeanValue f y = n y
    rw [hyMean, hrow]
    have hyReal : 0 < (m y).toReal :=
      ENNReal.toReal_pos (ne_of_gt hyM.1) (ne_of_lt hyM.2)
    change (m y).toReal * ((m y).toReal⁻¹ * n y) = n y
    field_simp [ne_of_gt hyReal]
  have hrowVolume : ∀ᵐ y ∂volume, m y ≠ 0 →
      (m y).toReal * h y = n y := by
    exact (ae_withDensity_iff hm).mp hrowIdentity
  have hmfinite : ∀ᵐ y ∂volume, m y < ∞ :=
    sourceJointDensitySecondMarginal_lt_top_ae f hf
  have hzero : ∀ y, m y = 0 → n y = 0 := by
    intro y hym
    have hsection : ∫⁻ x, f (x, y) ∂volume = 0 := by
      simpa [m, sourceJointDensitySecondMarginal] using hym
    have hfzero : (fun x : ℝ => f (x, y)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff (hf.comp
        (measurable_id.prodMk measurable_const))).mp hsection
    unfold n sourceJointDensityFirstMoment
    calc
      ∫ x, (f (x, y)).toReal * x ∂volume = ∫ x, (0 : ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [hfzero] with x hx
        simp [hx]
      _ = 0 := by
        simp
  filter_upwards [hmfinite, hrowVolume] with y hyFinite hyRow
  by_cases hyPos : 0 < m y
  · have hyNe : m y ≠ 0 := ne_of_gt hyPos
    have hyRealPos : 0 < (m y).toReal := ENNReal.toReal_pos hyNe (ne_of_lt hyFinite)
    change (m y).toReal *
      (if 0 < m y ∧ m y < ∞ then n y / (m y).toReal else 0) = n y
    rw [ite_eq_left ⟨hyPos, hyFinite⟩]
    field_simp [ne_of_gt hyRealPos]
  · have hyZero : m y = 0 := by
      rcases eq_or_ne (m y) 0 with h0 | h0
      · exact h0
      · exact (hyPos (pos_iff_ne_zero.mpr h0)).elim
    change (m y).toReal *
      (if 0 < m y ∧ m y < ∞ then n y / (m y).toReal else 0) = n y
    simp [hyZero, hzero y hyZero]

/-- For every Borel event in the conditioning coordinate, integration of the
conditional-mean ratio over that event equals integration of the first
coordinate over its inverse image. -/
theorem sourceJointDensityConditionalMeanValue_setIntegral_identity
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hFirst : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f))
    (C : Set ℝ) (hC : MeasurableSet C) :
    ∫ z in Prod.snd ⁻¹' C, sourceJointDensityConditionalMeanValue f z.2
        ∂((volume.prod volume).withDensity f) =
      ∫ z in Prod.snd ⁻¹' C, z.1
        ∂((volume.prod volume).withDensity f) := by
  classical
  let m := sourceJointDensitySecondMarginal f
  let h := sourceJointDensityConditionalMeanValue f
  let μ := (volume.prod volume).withDensity f
  let ν := volume.withDensity m
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' C
  let g : ℝ → ℝ := C.indicator h
  have hA : MeasurableSet A := measurable_snd hC
  have hν : ν = μ.map Prod.snd := by
    rw [sourceJointDensity_map_snd_eq_withDensity_marginal f hf]
  have hRatioInt := sourceJointDensityConditionalMeanValue_integrable f hf hFirst
  have hgInt : Integrable g ν := by
    exact hRatioInt.indicator hC
  have hgMeas : Measurable g :=
    (sourceJointDensityConditionalMeanValue_measurable f hf).indicator hC
  have hLeftMap : ∫ y, g y ∂ν = ∫ z, g z.2 ∂μ := by
    rw [hν]
    exact integral_map measurable_snd.aemeasurable hgMeas.aestronglyMeasurable
  have hLeft : ∫ z in A, h z.2 ∂μ = ∫ y, g y ∂ν := by
    calc
      ∫ z in A, h z.2 ∂μ = ∫ z, A.indicator (fun z : ℝ × ℝ => h z.2) z ∂μ := by
        rw [integral_indicator hA]
      _ = ∫ z, g z.2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with z
        change (if z.2 ∈ C then h z.2 else 0) =
          (if z.2 ∈ C then h z.2 else 0)
        rfl
      _ = ∫ y, g y ∂ν := hLeftMap.symm
  have hfinite : ∀ᵐ z ∂volume.prod volume, f z < ∞ := by
    have htotal : ∫⁻ z, f z ∂volume.prod volume = 1 := by
      rw [← setLIntegral_univ,
        ← withDensity_apply f MeasurableSet.univ]
      exact measure_univ
    apply ae_lt_top hf
    rw [htotal]
    exact ENNReal.one_ne_top
  have hMarginalFinite : ∀ᵐ y ∂volume, m y < ∞ :=
    sourceJointDensitySecondMarginal_lt_top_ae f hf
  have hLeftDensity : ∫ y, g y ∂ν =
      ∫ y, g y * (m y).toReal ∂volume := by
    calc
      ∫ y, g y ∂ν = ∫ y, (m y).toReal • g y ∂volume :=
        integral_withDensity_eq_integral_toReal_smul
          (sourceJointDensitySecondMarginal_measurable f hf) hMarginalFinite g
      _ = ∫ y, g y * (m y).toReal ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp [smul_eq_mul, mul_comm]
  have hRatioNumerator :=
    sourceJointDensityFirstMoment_mul_marginal_toReal_ae f hf hFirst
  have hLeftNumerator : ∫ y, g y * (m y).toReal ∂volume =
      ∫ y, C.indicator (sourceJointDensityFirstMoment f) y ∂volume := by
    apply integral_congr_ae
    filter_upwards [hRatioNumerator] with y hy
    by_cases hyC : y ∈ C
    · simpa [g, hyC, mul_comm] using hy
    · simp [g, hyC]
  have hRightInt : Integrable (A.indicator (fun z : ℝ × ℝ => z.1)) μ :=
    hFirst.indicator hA
  have hWeightedInt : Integrable
      (fun z : ℝ × ℝ => (f z).toReal * A.indicator (fun z => z.1) z)
      (volume.prod volume) := by
    have hconv := (integrable_withDensity_iff hf hfinite).1 hRightInt
    simpa [smul_eq_mul, mul_comm] using hconv
  have hRightDensity : ∫ z in A, z.1 ∂μ =
      ∫ z, (f z).toReal * A.indicator (fun z : ℝ × ℝ => z.1) z
        ∂volume.prod volume := by
    rw [← integral_indicator hA]
    rw [integral_withDensity_eq_integral_toReal_smul hf hfinite
      (A.indicator (fun z : ℝ × ℝ => z.1))]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [smul_eq_mul]
  have hFubini : ∫ z, (f z).toReal * A.indicator
      (fun z : ℝ × ℝ => z.1) z ∂volume.prod volume =
      ∫ y, C.indicator (sourceJointDensityFirstMoment f) y ∂volume := by
    rw [integral_prod_symm _ hWeightedInt]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hyC : y ∈ C
    · simp [A, hyC, sourceJointDensityFirstMoment]
    · simp [A, hyC]
  calc
    ∫ z in A, h z.2 ∂μ = ∫ y, g y ∂ν := hLeft
    _ = ∫ y, C.indicator (sourceJointDensityFirstMoment f) y ∂volume :=
      hLeftDensity.trans hLeftNumerator
    _ = ∫ z, (f z).toReal * A.indicator (fun z : ℝ × ℝ => z.1) z
        ∂volume.prod volume := hFubini.symm
    _ = ∫ z in A, z.1 ∂μ := hRightDensity.symm

/-- Transfer the Borel-event identity to any probability model whose pair
`(X,Y)` has the specified joint density. -/
theorem sourceJointDensityConditionalMeanValue_pair_setIntegral_identity
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hJoint : P.map (fun ω => (X ω, Y ω)) =
      (volume.prod volume).withDensity f)
    (hXInt : Integrable X P)
    (C : Set ℝ) (hC : MeasurableSet C) :
    ∫ ω in Y ⁻¹' C, sourceJointDensityConditionalMeanValue f (Y ω) ∂P =
      ∫ ω in Y ⁻¹' C, X ω ∂P := by
  classical
  let pair : Ω → ℝ × ℝ := fun ω => (X ω, Y ω)
  let A : Set (ℝ × ℝ) := Prod.snd ⁻¹' C
  let B : Set Ω := Y ⁻¹' C
  have hPair : Measurable pair := hX.prodMk hY
  have hA : MeasurableSet A := measurable_snd hC
  have hB : MeasurableSet B := hY hC
  have hXJoint : Integrable (fun z : ℝ × ℝ => z.1)
      ((volume.prod volume).withDensity f) := by
    have hmap := (integrable_map_measure measurable_fst.aestronglyMeasurable
      hPair.aemeasurable).2 hXInt
    simpa [pair, hJoint] using hmap
  have hHJoint : Integrable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2)
      ((volume.prod volume).withDensity f) := by
    have hHMeas : Measurable
        (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2) :=
      (sourceJointDensityConditionalMeanValue_measurable f hf).comp measurable_snd
    have hcomp := sourceJointDensityConditionalMeanValue_comp_snd_integrable
      P X Y hX hY f hf hJoint hXInt
    have hmap := (integrable_map_measure
      hHMeas.aestronglyMeasurable
      hPair.aemeasurable).2 hcomp
    simpa [pair, hJoint] using hmap
  have hHMap : Integrable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2)
      (P.map pair) := by
    rw [hJoint]
    exact hHJoint
  have hHMeas : Measurable
      (fun z : ℝ × ℝ => sourceJointDensityConditionalMeanValue f z.2) :=
    (sourceJointDensityConditionalMeanValue_measurable f hf).comp measurable_snd
  have hLeftTransport :
      ∫ ω in B, sourceJointDensityConditionalMeanValue f (Y ω) ∂P =
        ∫ z in A, sourceJointDensityConditionalMeanValue f z.2
          ∂P.map pair := by
    rw [← integral_indicator hB, ← integral_indicator hA]
    rw [integral_map hPair.aemeasurable
      ((hHMap.indicator hA).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [A, B, pair, Set.indicator]
  have hRightTransport :
      ∫ ω in B, X ω ∂P = ∫ z in A, z.1 ∂P.map pair := by
    have hpairX : Integrable (fun z : ℝ × ℝ => z.1) (P.map pair) := by
      rw [hJoint]
      exact hXJoint
    rw [← integral_indicator hB, ← integral_indicator hA]
    rw [integral_map hPair.aemeasurable
      ((hpairX.indicator hA).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards [] with ω
    simp [A, B, pair, Set.indicator]
  have hcanonical :=
    sourceJointDensityConditionalMeanValue_setIntegral_identity f hf hXJoint C hC
  rw [← hJoint] at hcanonical
  exact hLeftTransport.trans (hcanonical.trans hRightTransport.symm)

/-- The test identity holds on every set in `sigma(Y)`, since measurable sets
for the comap sigma algebra are precisely Borel preimages under `Y`. -/
theorem sourceJointDensityConditionalMeanValue_conditionalExpectation_test
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hJoint : P.map (fun ω => (X ω, Y ω)) =
      (volume.prod volume).withDensity f)
    (hXInt : Integrable X P)
    (B : Set Ω)
    (hB : @MeasurableSet Ω (MeasurableSpace.comap Y (borel ℝ)) B) :
    ∫ ω in B, sourceJointDensityConditionalMeanValue f (Y ω) ∂P =
      ∫ ω in B, X ω ∂P := by
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  exact sourceJointDensityConditionalMeanValue_pair_setIntegral_identity
    P X Y hX hY f hf hJoint hXInt C hC

/-- The density-ratio candidate evaluated at `Y` is measurable with respect
to the sigma algebra generated by `Y`. -/
theorem sourceJointDensityConditionalMeanValue_comap_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    Measurable[MeasurableSpace.comap Y (borel ℝ)]
      (fun ω => sourceJointDensityConditionalMeanValue f (Y ω)) := by
  have hY : Measurable[MeasurableSpace.comap Y (borel ℝ), borel ℝ] Y :=
    measurable_iff_comap_le.mpr le_rfl
  exact (sourceJointDensityConditionalMeanValue_measurable f hf).comp hY

/-- The continuous density-ratio formula is a version of the conditional
expectation of `X` given `sigma(Y)`, under exactly the joint-density and
integrability hypotheses of the source claim. -/
theorem sourceJointDensityConditionalMeanValue_ae_eq_condExp
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume.prod volume).withDensity f)]
    (hJoint : P.map (fun ω => (X ω, Y ω)) =
      (volume.prod volume).withDensity f)
    (hXInt : Integrable X P) :
    (fun ω => sourceJointDensityConditionalMeanValue f (Y ω)) =ᵐ[P]
    P[X | MeasurableSpace.comap Y (borel ℝ)] := by
  let G : Ω → ℝ := fun ω => sourceJointDensityConditionalMeanValue f (Y ω)
  have hle : MeasurableSpace.comap Y (borel ℝ) ≤ ‹MeasurableSpace Ω› :=
    hY.comap_le
  have hGInt : Integrable G P := by
    exact sourceJointDensityConditionalMeanValue_comp_snd_integrable
      P X Y hX hY f hf hJoint hXInt
  have hTest : ∀ s, MeasurableSet[MeasurableSpace.comap Y (borel ℝ)] s →
      P s < ∞ →
      ∫ ω in s, G ω ∂P = ∫ ω in s, X ω ∂P := by
    intro s hs _
    obtain ⟨C, hC, hEq⟩ := MeasurableSpace.measurableSet_comap.mp hs
    rw [← hEq]
    exact sourceJointDensityConditionalMeanValue_pair_setIntegral_identity
      P X Y hX hY f hf hJoint hXInt C hC
  change G =ᵐ[P] P[X | MeasurableSpace.comap Y (borel ℝ)]
  exact ae_eq_condExp_of_forall_setIntegral_eq hle hXInt
    (fun _ _ _ => hGInt.integrableOn) hTest
    (sourceJointDensityConditionalMeanValue_comap_measurable Y f hf).aestronglyMeasurable

end ProSto.Conditioning
