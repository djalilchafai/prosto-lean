import ProSto.Brownian.BrownianStrongLawArbitraryInitial
import ProSto.Brownian.SourceStrongLawIntervalDoob
import ProSto.Brownian.EnglishBrownianInitialSourceResolution

/-! The English strong law with a possibly dependent random starting value,
and the translated martingale used in its continuous-time maximal estimate. -/
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

theorem IsEnglishSourceBrownian.coordinate_strong_law_arbitrary_start
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B) (i : Fin d) :
    let X := fun t ω => B t ω i
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => X t ω / (t : ℝ)) atTop (𝓝 0)) ∧
    ∀ p : ℝ, 1 ≤ p → MemLp (X 0) (ENNReal.ofReal p) P →
      (∀ t : ℝ≥0, MemLp (fun ω => X t ω / (t : ℝ)) (ENNReal.ofReal p) P) ∧
      Tendsto (fun t : ℝ≥0 => lpNorm (fun ω => X t ω / (t : ℝ)) (ENNReal.ofReal p) P)
        atTop (𝓝 0) := by
  apply MBSLLN_arbitrary_initial_source_theorem
  · intro n u hu
    exact (hB.hasIndepIncrements n u hu).comp (fun _ => fun x : Fin d → ℝ => x i)
      (fun _ => measurable_pi_apply i)
  · intro s t hst
    exact ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 (t-s)) i).hasLaw).comp
      (hB.increment_law s t hst)
  · exact hB.continuous_ae.mono fun _ h => (continuous_apply i).comp h

theorem IsEnglishSourceBrownian.shifted_coordinate_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsEnglishSourceBrownian d P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (i : Fin d) (a : ℝ≥0) :
    let F := Filtration.natural B (fun t => (hB.measurable t).stronglyMeasurable)
    let G : Filtration ℝ≥0 mΩ :=
      ⟨fun t => F (a+t), fun _ _ h => F.mono (add_le_add_right h a), fun t => F.le (a+t)⟩
    Martingale (fun t ω => B (a+t) ω i) G P := by
  have hM := (hB.isFrench_of_deterministic_initial 0 h0).natural_fromStart.coordinate_martingale i
    ((hB.zeroStart_coordinate_isBrownianReal h0 i).toIsPreBrownianReal.integrable_eval 0)
  exact ⟨fun _ => hM.stronglyMeasurable _,
    fun _ _ h => hM.condExp_ae_eq (add_le_add_right h a)⟩

end ProSto.Brownian
