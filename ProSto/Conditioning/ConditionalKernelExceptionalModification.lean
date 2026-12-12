import ProSto.Conditioning.ConditionalKernelRationalEndpointProperties
import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes

/-!
# Everywhere versions of the rational conditional CDFs

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1070–1078. On the
single measurable exceptional set, this module replaces every rational density
by the source's point mass CDF `1_{z₀ ≤ r}`. The replacement is measurable,
preserves every Radon–Nikodym integral identity, and gives a rational CDF at
every parameter. Mathlib's Stieltjes extension is used only for the source's
infimum construction on real thresholds; no measure `Q_y` is constructed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The original RN densities, viewed as real-valued functions in `[0,1]`. -/
noncomputable def rationalHalfLineDensityReal
    (ρ : Measure (F × ℝ)) (y : F) (r : ℚ) : ℝ :=
  (jointRationalHalfLineDensity ρ r y).toReal

theorem measurable_rationalHalfLineDensityReal
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    Measurable (rationalHalfLineDensityReal ρ) := by
  apply measurable_pi_iff.mpr
  intro r
  exact ENNReal.measurable_toReal.comp
    (exists_jointRationalHalfLineDensity ρ r).1

/-- The real RN densities satisfy all rational CDF properties almost
everywhere, by transporting the ENNReal properties from the preceding module. -/
theorem rationalHalfLineDensityReal_isRatStieltjesPoint_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      ProbabilityTheory.IsRatStieltjesPoint (rationalHalfLineDensityReal ρ) y := by
  have hprops := jointRationalHalfLineDensity_distribution_properties_ae ρ
  filter_upwards [hprops] with y hy
  rcases hy with ⟨hmono, hright, hbot, htop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s hrs
    exact ENNReal.toReal_mono
      (ne_of_lt (lt_of_le_of_lt
        ((exists_jointRationalHalfLineDensity ρ s).2.1 y) ENNReal.one_lt_top))
      (hmono r s hrs)
  · exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htop
  · exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hbot
  · intro r
    have hfinite : ∀ q : {q : ℚ // r < q},
        jointRationalHalfLineDensity ρ q.1 y ≠ ⊤ := by
      intro q
      exact ne_of_lt (lt_of_le_of_lt
        ((exists_jointRationalHalfLineDensity ρ q.1).2.1 y) ENNReal.one_lt_top)
    have htoRealInf := ENNReal.toReal_iInf hfinite
    change (⨅ q : {q : ℚ // r < q},
        (jointRationalHalfLineDensity ρ q.1 y).toReal) =
      (jointRationalHalfLineDensity ρ r y).toReal
    calc
      (⨅ q : {q : ℚ // r < q},
          (jointRationalHalfLineDensity ρ q.1 y).toReal) =
        (⨅ q : {q : ℚ // r < q}, jointRationalHalfLineDensity ρ q.1 y).toReal :=
          htoRealInf.symm
      _ = (jointRationalHalfLineDensity ρ r y).toReal :=
        congrArg ENNReal.toReal (hright r).symm

/-- The measurable set where the original rational family already has all
source properties. -/
def rationalHalfLineDensityGoodSet (ρ : Measure (F × ℝ)) : Set F :=
  {y | ProbabilityTheory.IsRatStieltjesPoint (rationalHalfLineDensityReal ρ) y}

theorem measurableSet_rationalHalfLineDensityGoodSet
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    MeasurableSet (rationalHalfLineDensityGoodSet ρ) := by
  exact ProbabilityTheory.measurableSet_isRatStieltjesPoint
    (measurable_rationalHalfLineDensityReal ρ)

/-- The fixed replacement CDF from the source, corresponding to the point
mass at `z₀`. -/
noncomputable def sourcePointMassRationalCDF (z₀ : ℝ) (r : ℚ) : ℝ :=
  if z₀ ≤ (r : ℝ) then 1 else 0

theorem sourcePointMassRationalCDF_isRatStieltjesPoint (z₀ : ℝ) (y : F) :
    ProbabilityTheory.IsRatStieltjesPoint
      (fun _ : F => sourcePointMassRationalCDF z₀) y := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r s hrs
    by_cases hr : z₀ ≤ (r : ℝ)
    · have hrsReal : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast hrs
      have hs : z₀ ≤ (s : ℝ) := hr.trans hrsReal
      simp [sourcePointMassRationalCDF, hr, hs]
    · by_cases hs : z₀ ≤ (s : ℝ) <;>
        simp [sourcePointMassRationalCDF, hr, hs]
  · have hEventually : ∀ᶠ r : ℚ in atTop, z₀ ≤ (r : ℝ) := by
      obtain ⟨q, hq⟩ := exists_rat_gt z₀
      filter_upwards [eventually_ge_atTop q] with r hr
      exact hq.le.trans (by exact_mod_cast hr)
    have hEq : (fun r : ℚ => sourcePointMassRationalCDF z₀ r) =ᶠ[atTop]
        fun _ => (1 : ℝ) := by
      filter_upwards [hEventually] with r hr
      simp [sourcePointMassRationalCDF, hr]
    exact tendsto_const_nhds.congr' hEq.symm
  · have hEventually : ∀ᶠ r : ℚ in atBot, (r : ℝ) < z₀ := by
      obtain ⟨q, hq⟩ := exists_rat_lt z₀
      filter_upwards [eventually_le_atBot q] with r hr
      exact (by exact_mod_cast hr : (r : ℝ) ≤ (q : ℝ)).trans_lt hq
    have hEq : (fun r : ℚ => sourcePointMassRationalCDF z₀ r) =ᶠ[atBot]
        fun _ => (0 : ℝ) := by
      filter_upwards [hEventually] with r hr
      simp [sourcePointMassRationalCDF, not_le_of_gt hr]
    exact tendsto_const_nhds.congr' hEq.symm
  · intro t
    have hBdd : BddBelow (Set.range fun q : {q : ℚ // t < q} =>
        sourcePointMassRationalCDF z₀ q.1) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      simp only [sourcePointMassRationalCDF]
      split_ifs <;> norm_num
    by_cases ht : z₀ ≤ (t : ℝ)
    · refine le_antisymm ?_ ?_
      · obtain ⟨q, htq⟩ := exists_rat_gt t
        have htqReal : (t : ℝ) < (q : ℝ) := by exact_mod_cast htq
        have hq : z₀ ≤ (q : ℝ) := ht.trans htqReal.le
        have hInf : (⨅ q : {q : ℚ // t < q},
            sourcePointMassRationalCDF z₀ q.1) ≤ sourcePointMassRationalCDF z₀ q :=
          ciInf_le hBdd ⟨q, htq⟩
        have hqval : sourcePointMassRationalCDF z₀ q = 1 := by
          simp [sourcePointMassRationalCDF, hq]
        have htval : sourcePointMassRationalCDF z₀ t = 1 := by
          simp [sourcePointMassRationalCDF, ht]
        calc
          _ ≤ sourcePointMassRationalCDF z₀ q := hInf
          _ = sourcePointMassRationalCDF z₀ t := hqval.trans htval.symm
      · apply le_ciInf
        intro q
        have htqReal : (t : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2
        have hq : z₀ ≤ (q.1 : ℝ) := ht.trans htqReal.le
        simp [sourcePointMassRationalCDF, ht, hq]
    · have htz : (t : ℝ) < z₀ := lt_of_not_ge ht
      refine le_antisymm ?_ ?_
      · obtain ⟨q, htq, hqz⟩ := exists_rat_btwn htz
        have htqRat : t < q := by exact_mod_cast htq
        have hInf : (⨅ q : {q : ℚ // t < q},
            sourcePointMassRationalCDF z₀ q.1) ≤ sourcePointMassRationalCDF z₀ q :=
          ciInf_le hBdd ⟨q, htqRat⟩
        have hqval : sourcePointMassRationalCDF z₀ q = 0 := by
          simp [sourcePointMassRationalCDF, not_le_of_gt hqz]
        have htval : sourcePointMassRationalCDF z₀ t = 0 := by
          simp [sourcePointMassRationalCDF, ht]
        calc
          _ ≤ sourcePointMassRationalCDF z₀ q := hInf
          _ = sourcePointMassRationalCDF z₀ t := hqval.trans htval.symm
      · apply le_ciInf
        intro q
        simp only [sourcePointMassRationalCDF]
        split_ifs <;> norm_num

/-- Source version: keep the original RN family on its common good set and
replace it by the point-mass CDF at `z₀` on the exceptional set. -/
noncomputable def modifiedRationalHalfLineCDF
    (ρ : Measure (F × ℝ)) (z₀ : ℝ) (y : F) (r : ℚ) : ℝ := by
  classical
  exact if y ∈ rationalHalfLineDensityGoodSet ρ then
    rationalHalfLineDensityReal ρ y r
  else sourcePointMassRationalCDF z₀ r

theorem measurable_modifiedRationalHalfLineCDF
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) :
    Measurable (modifiedRationalHalfLineCDF ρ z₀) := by
  classical
  apply measurable_pi_iff.mpr
  intro r
  change Measurable (fun y => if y ∈ rationalHalfLineDensityGoodSet ρ then
    rationalHalfLineDensityReal ρ y r else sourcePointMassRationalCDF z₀ r)
  exact Measurable.ite (measurableSet_rationalHalfLineDensityGoodSet ρ)
    (measurable_pi_iff.mp (measurable_rationalHalfLineDensityReal ρ) r)
    measurable_const

theorem isMeasurableRatCDF_modifiedRationalHalfLineCDF
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) :
    ProbabilityTheory.IsMeasurableRatCDF (modifiedRationalHalfLineCDF ρ z₀) where
  isRatStieltjesPoint y := by
    classical
    unfold modifiedRationalHalfLineCDF
    have hfun : (fun a : F => if a ∈ rationalHalfLineDensityGoodSet ρ then
        rationalHalfLineDensityReal ρ a else sourcePointMassRationalCDF z₀) =
        (fun a r => if a ∈ rationalHalfLineDensityGoodSet ρ then
          rationalHalfLineDensityReal ρ a r else sourcePointMassRationalCDF z₀ r) := by
      funext a r
      by_cases h : a ∈ rationalHalfLineDensityGoodSet ρ <;> simp [h]
    rw [← hfun]
    exact ProbabilityTheory.IsRatStieltjesPoint.ite
      (fun a => a ∈ rationalHalfLineDensityGoodSet ρ)
      (by
        intro hy
        simpa [rationalHalfLineDensityGoodSet] using hy)
      (by intro _; exact sourcePointMassRationalCDF_isRatStieltjesPoint z₀ y)
  measurable := measurable_modifiedRationalHalfLineCDF ρ z₀

/-- The replacement changes no RN integral: its ENNReal embedding is almost
everywhere the original clipped RN density. -/
theorem modifiedRationalHalfLineCDF_rn_integral
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ)
    {B : Set F} (hB : MeasurableSet B) (r : ℚ) :
    ρ (B ×ˢ Set.Iic (r : ℝ)) =
      ∫⁻ y in B, ENNReal.ofReal (modifiedRationalHalfLineCDF ρ z₀ y r)
        ∂jointFirstMarginal ρ := by
  have hGood : ∀ᵐ y ∂jointFirstMarginal ρ,
      y ∈ rationalHalfLineDensityGoodSet ρ := by
    simpa [rationalHalfLineDensityGoodSet] using
      rationalHalfLineDensityReal_isRatStieltjesPoint_ae ρ
  have hAE : (fun y => ENNReal.ofReal
      (modifiedRationalHalfLineCDF ρ z₀ y r)) =ᵐ[jointFirstMarginal ρ]
      jointRationalHalfLineDensity ρ r := by
    filter_upwards [hGood] with y hy
    have hy' : ProbabilityTheory.IsRatStieltjesPoint
        (rationalHalfLineDensityReal ρ) y := by
      simpa [rationalHalfLineDensityGoodSet] using hy
    have hlt : jointRationalHalfLineDensity ρ r y < ⊤ :=
      lt_of_le_of_lt ((exists_jointRationalHalfLineDensity ρ r).2.1 y)
        ENNReal.one_lt_top
    rw [modifiedRationalHalfLineCDF, ite_eq_left hy]
    change ENNReal.ofReal ((jointRationalHalfLineDensity ρ r y).toReal) = _
    exact ENNReal.ofReal_toReal hlt.ne
  calc
    ρ (B ×ˢ Set.Iic (r : ℝ)) =
        ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂jointFirstMarginal ρ :=
      (exists_jointRationalHalfLineDensity ρ r).2.2 B hB
    _ = ∫⁻ y in B, ENNReal.ofReal
        (modifiedRationalHalfLineCDF ρ z₀ y r) ∂jointFirstMarginal ρ :=
      setLIntegral_congr_fun_ae hB
        (hAE.symm.mono fun y hy _ => hy)

/-- The real-threshold CDF `F_y(t)=inf_{r>t} f_r(y)`. It is packaged as the
corresponding Stieltjes function so Mathlib supplies monotonicity, right
continuity, and both endpoint limits. -/
noncomputable def modifiedConditionalDistributionFunction
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) : StieltjesFunction ℝ :=
  (isMeasurableRatCDF_modifiedRationalHalfLineCDF ρ z₀).stieltjesFunction y

theorem modifiedConditionalDistributionFunction_eq_iInf
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (z₀ : ℝ) (y : F) (t : ℝ) :
    modifiedConditionalDistributionFunction ρ z₀ y t =
      ⨅ r : {r : ℚ // t < (r : ℝ)}, modifiedRationalHalfLineCDF ρ z₀ y r.1 := by
  unfold modifiedConditionalDistributionFunction
  change ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunctionAux
      (modifiedRationalHalfLineCDF ρ z₀) y t = _
  rw [ProbabilityTheory.IsMeasurableRatCDF.stieltjesFunctionAux_def]

end ProSto.Conditioning
