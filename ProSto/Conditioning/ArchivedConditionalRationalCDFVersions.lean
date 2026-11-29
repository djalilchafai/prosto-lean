import ProSto.Conditioning.ConditionalKernelExceptionalModification
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The commented passage at `ch-conditionnement.tex:1039–1042` describes
constructing conditional CDFs on rational half-lines and choosing their
versions outside one null set. Here the same measurable null set works for
every rational cut, its RN derivative, and the rational CDF properties. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace ProSto.Conditioning

theorem source_archived_rational_cdf_versions_single_exception
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → F) (Z : Ω → ℝ)
    (hY : Measurable Y) (hZ : Measurable Z) :
    let ρ := P.map (fun ω => (Y ω, Z ω))
    let ν := P.map Y
    ∃ (f : F → ℚ → ℝ) (N : Set F), Measurable f ∧ MeasurableSet N ∧ ν N = 0 ∧
      (∀ y q, f y q ∈ Icc (0:ℝ) 1) ∧
      (∀ (q : ℚ) (B : Set F), MeasurableSet B →
        (P {ω | Y ω ∈ B ∧ Z ω ≤ (q:ℝ)}).toReal = ∫ y in B, f y q ∂ν) ∧
      ∀ y ∉ N, IsRatStieltjesPoint f y ∧
        ∀ q : ℚ, ENNReal.ofReal (f y q) = (jointRationalHalfLineSubmeasure ρ q).rnDeriv ν y := by
  intro ρ ν
  have hp := hY.prodMk hZ
  let _ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hm : jointFirstMarginal ρ = ν := by
    change (P.map (fun ω => (Y ω, Z ω))).map Prod.fst = P.map Y
    rw [Measure.map_map measurable_fst hp]
    rfl
  let f := rationalHalfLineDensityReal ρ
  let g := jointRationalHalfLineDensity ρ
  let d (q : ℚ) := (jointRationalHalfLineSubmeasure ρ q).rnDeriv ν
  have h1 (q : ℚ) (y : F) : g q y ≤ 1 := (exists_jointRationalHalfLineDensity ρ q).2.1 y
  have hlt (q : ℚ) (y : F) : g q y < ∞ := (h1 q y).trans_lt ENNReal.one_lt_top
  have hcut (q : ℚ) : g q =ᵐ[ν] d q := by
    let m := jointRationalHalfLineSubmeasure ρ q
    have hdom : m ≤ ν := hm ▸ jointRationalHalfLineSubmeasure_le_marginal ρ q
    let _ : IsFiniteMeasure m := ⟨(hdom univ).trans_lt (measure_lt_top _ _)⟩
    have hh := Measure.rnDeriv_le_one_of_le hdom
    filter_upwards [hh] with y hy
    change min (m.rnDeriv (jointFirstMarginal ρ) y) 1 = m.rnDeriv ν y
    rw [hm]
    exact min_eq_left hy
  let G := rationalHalfLineDensityGoodSet ρ ∩ ⋂ q : ℚ, {y | g q y = d q y}
  have hGm : MeasurableSet G := (measurableSet_rationalHalfLineDensityGoodSet ρ).inter
    (MeasurableSet.iInter fun q => measurableSet_eq_fun (exists_jointRationalHalfLineDensity ρ q).1
      (Measure.measurable_rnDeriv _ _))
  have hGae : ∀ᵐ y ∂ν, y ∈ G := by
    have hgood := rationalHalfLineDensityReal_isRatStieltjesPoint_ae ρ
    rw [hm] at hgood
    filter_upwards [hgood, ae_all_iff.mpr hcut] with y hprop heq
    exact ⟨hprop, mem_iInter.mpr heq⟩
  refine ⟨f,Gᶜ,measurable_rationalHalfLineDensityReal ρ,hGm.compl,ae_iff.mp hGae,?_,?_,?_⟩
  · intro y q
    change (g q y).toReal ∈ Icc (0:ℝ) 1
    exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono (by simp) (h1 q y)⟩
  · intro q B hB
    have hi := integral_toReal (μ := ν.restrict B)
      ((exists_jointRationalHalfLineDensity ρ q).1.aemeasurable) (Eventually.of_forall (hlt q))
    have hrect := (exists_jointRationalHalfLineDensity ρ q).2.2 B hB
    rw [hm] at hrect
    change _ = ∫ y in B, (g q y).toReal ∂ν
    rw [hi, ← hrect]
    congr 1
    exact (Measure.map_apply hp (hB.prod measurableSet_Iic)).symm
  · intro y hy
    have hyG : y ∈ G := notMem_compl_iff.mp hy
    refine ⟨hyG.1,fun q => ?_⟩
    change ENNReal.ofReal (g q y).toReal = d q y
    rw [ENNReal.ofReal_toReal (hlt q y).ne]
    exact mem_iInter.mp hyG.2 q

end ProSto.Conditioning
