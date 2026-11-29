import ProSto.Conditioning.SourceConditionalLawRationalDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The original-variable version of the rational half-line Radon–Nikodym step
in the disintegration proof, `ch-conditionnement.tex`, lines 1043–1055. -/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section
namespace ProSto.Conditioning

/-- Simultaneously indexed by rational cuts, the source densities are actually
[0,1]-valued measurable functions on the arbitrary measurable conditioning
space. Their integrals recover the joint rectangle probabilities on Ω. -/
theorem source_rational_cut_densities_on_original_space
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → F) (Z : Ω → ℝ) (hY : Measurable Y) (hZ : Measurable Z) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    let ν := P.map Y
    let νr := jointRationalHalfLineSubmeasure ρ
    ∃ f : ℚ → F → Icc (0:ℝ) 1, ∀ r : ℚ,
      IsFiniteMeasure (νr r) ∧ νr r ≤ ν ∧ Measurable (f r) ∧
      (fun y => ENNReal.ofReal (f r y : ℝ)) =ᵐ[ν] (νr r).rnDeriv ν ∧
      ∀ B : Set F, MeasurableSet B →
        νr r B = ρ (B ×ˢ Iic (r : ℝ)) ∧
        νr r B = P {ω | Y ω ∈ B ∧ Z ω ≤ (r : ℝ)} ∧
        (νr r B).toReal = ∫ y in B, (f r y : ℝ) ∂ν := by
  intro ρ ν νr
  have hpair := hY.prodMk hZ
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hmarg : jointFirstMarginal ρ = ν := by
    change (P.map (fun ω => (Y ω, Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hpair]
    rfl
  let g := jointRationalHalfLineDensity ρ
  have hg (r : ℚ) := source_conditionalLaw_rational_density ρ r
  have hg1 (r : ℚ) (y : F) : g r y ≤ 1 := (hg r).2.1 y
  have hfin (r : ℚ) (y : F) : g r y < ∞ := (hg1 r y).trans_lt ENNReal.one_lt_top
  let f : ℚ → F → Icc (0:ℝ) 1 := fun r y => ⟨(g r y).toReal, ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono (by simp) (hg1 r y)⟩
  refine ⟨f,fun r => ?_⟩
  have hdom : νr r ≤ ν := hmarg ▸ jointRationalHalfLineSubmeasure_le_marginal ρ r
  let _ : IsFiniteMeasure (νr r) := ⟨(hdom univ).trans_lt (measure_lt_top _ _)⟩
  refine ⟨inferInstance,hdom,((hg r).1.ennreal_toReal).subtype_mk,?_,?_⟩
  · have hrn := Measure.rnDeriv_le_one_of_le hdom
    filter_upwards [hrn] with y hy
    change ENNReal.ofReal (g r y).toReal = (νr r).rnDeriv ν y
    rw [ENNReal.ofReal_toReal (hfin r y).ne]
    change min ((νr r).rnDeriv (jointFirstMarginal ρ) y) 1 = _
    rw [hmarg]
    exact min_eq_left hy
  · intro B hB
    have hrect := jointRationalHalfLineSubmeasure_apply ρ r hB
    refine ⟨hrect,?_,?_⟩
    · rw [hrect, Measure.map_apply hpair (hB.prod measurableSet_Iic)]
      rfl
    · have hi := integral_toReal (μ := ν.restrict B)
        (show AEMeasurable (g r) _ from (hg r).1.aemeasurable)
        (Eventually.of_forall (hfin r))
      change (νr r B).toReal = ∫ y in B, (g r y).toReal ∂ν
      rw [hi, hrect, (hg r).2.2 B hB, hmarg]

end ProSto.Conditioning
