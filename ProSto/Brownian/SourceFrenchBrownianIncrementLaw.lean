import ProSto.Brownian.EnglishBrownianInitialDefinitions

/-! The joint law of the increments in the French Lévy process remark,
`ch-brownien.tex`, lines 264–268. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Along any ordered grid, the successive increments are independent and their
joint law is the product of the centered Gaussian laws indexed by the time gaps. -/
theorem IsFrenchSourceBrownian.stationary_independent_increments
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω - B (u i.castSucc) ω) P ∧
      HasLaw (fun ω (i : Fin n) => B (u i.succ) ω - B (u i.castSucc) ω)
        (Measure.pi (fun i : Fin n => sourceBrownianGaussian d (u i.succ - u i.castSucc))) P := by
  have hind := hB.toIsEnglishSourceBrownian.hasIndepIncrements n u hu
  have hm (i : Fin n) : Measurable (fun ω => B (u i.succ) ω - B (u i.castSucc) ω) :=
    (hB.measurable _).sub (hB.measurable _)
  refine ⟨hind, (Measurable.of_eval hm).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mp hind]
  congr 1
  funext i
  exact (hB.increment_law _ _ (hu (Fin.castSucc_le_succ i))).map_eq

end ProSto.Brownian
