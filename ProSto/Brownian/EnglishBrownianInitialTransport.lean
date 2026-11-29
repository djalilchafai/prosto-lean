import ProSto.Brownian.EnglishBrownianInitialGaussian

/-! Pullback on an actual original probability space, retaining the complete
finite-grid independence rather than only marginal increment laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.comp_measurePreserving
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {d : ℕ} {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (f : Ξ → Ω) (hf : MeasurePreserving f Q P) :
    IsEnglishSourceBrownian d Q (fun t ω => B t (f ω)) := by
  refine ⟨fun t => (hB.measurable t).comp hf.measurable,?_,?_,?_⟩
  · exact hf.quasiMeasurePreserving.ae hB.continuous_ae
  · intro n u hu hs
    have hn (i : Fin n) := hB.increment_law (u i.castSucc) (u i.succ)
      (hs.monotone (Fin.castSucc_le_succ i))
    have hq (i : Fin n) := (hn i).comp hf.hasLaw
    apply (iIndepFun_iff_hasLaw_pi_pi hq).mpr
    exact ((hB.independent n u hu hs).hasLaw_pi hn).comp hf.hasLaw
  · intro s t hst
    exact (hB.increment_law s t hst).comp hf.hasLaw
end ProSto.Brownian
