import ProSto.Brownian.WienerSourcePathSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Strictly positive time evaluations already generate the cylindrical
sigma algebra on continuous paths; time zero follows by a genuine limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceWiener_positive_cylindrical_sigma (d : ℕ) :
    (inferInstance : MeasurableSpace (SourceWienerPath d)) =
      ⨆ t : {t : ℝ≥0 // 0<t}, MeasurableSpace.comap (sourceWienerEvaluation d t.val) inferInstance := by
  let m : MeasurableSpace (SourceWienerPath d) :=
    ⨆ t : {t : ℝ≥0 // 0<t}, MeasurableSpace.comap (sourceWienerEvaluation d t.val) inferInstance
  have hmpos (t : ℝ≥0) (ht : 0<t) : Measurable[m] (sourceWienerEvaluation d t) :=
    (comap_measurable _).mono (le_iSup_of_le ⟨t,ht⟩ le_rfl) le_rfl
  let eps := fun n : ℕ => (((n+1 : ℕ) : ℝ≥0))⁻¹
  have hep (n : ℕ) : 0<eps n := by dsimp [eps]; positivity
  have het : Tendsto eps atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hm0 : Measurable[m] (sourceWienerEvaluation d 0) := by
    apply measurable_of_tendsto_metrizable (fun n => hmpos (eps n) (hep n))
    exact tendsto_pi_nhds.mpr (fun w => w.continuous.tendsto 0 |>.comp het)
  have hmall (t : ℝ≥0) : Measurable[m] (sourceWienerEvaluation d t) := by
    by_cases ht : t=0
    · simpa only [ht] using hm0
    · exact hmpos t (lt_of_le_of_ne bot_le (Ne.symm ht))
  apply le_antisymm
  · rw [sourceWiener_cylindrical_sigma]
    exact iSup_le (fun t => (hmall t).comap_le)
  · exact iSup_le (fun t => (sourceWienerEvaluation_measurable d t.val).comap_le)

end ProSto.Brownian
