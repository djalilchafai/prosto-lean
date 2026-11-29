import ProSto.Basics.StableLevySeriesProcessIncrementLaws
import ProSto.Basics.StableLevyCanonicalNonGaussianLaw

/-! Actual stationary scalar increment and marginal laws of the series
model, including zero time and genuinely non-Gaussian time-one law. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevySeriesProcess_sub_hasLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω : StableLevySeriesProcessSample => stableLevySeriesProcess α p t ω-stableLevySeriesProcess α p s ω)
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (t-s)) (stableLevySeriesProcessInput α p) := by
  let v : Fin 2 → ℝ≥0 := ![s,t]
  have hv : Monotone v := Fin.monotone_iff_le_succ.mpr (by
    intro i
    have hi : i = 0 := Fin.eq_zero i
    subst i
    exact hst)
  let ν := fun j : Fin 1 => stableLevyProcessMarginal α p hα hα2 hp0 hp1 (v j.succ-v j.castSucc)
  have hl := stableLevySeriesProcess_increment_vector_law α p hα hα2 hp0 hp1 v hv
  have he : HasLaw (fun z : Fin 1 → ℝ => z 0) (ν 0) (Measure.pi ν) := (measurePreserving_eval ν 0).hasLaw
  exact he.fun_comp hl

theorem stableLevySeriesProcess_marginal_hasLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    HasLaw (stableLevySeriesProcess α p t) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t) (stableLevySeriesProcessInput α p) := by
  have hl := stableLevySeriesProcess_sub_hasLaw α p hα hα2 hp0 hp1 0 t (bot_le)
  simp only [tsub_zero] at hl
  apply hl.congr
  exact Eventually.of_forall (fun ω => by dsimp only;rw [stableLevySeriesProcess_zero,sub_zero])

theorem stableLevySeriesProcess_time_one_not_gaussian (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (v : ℝ≥0) :
    (stableLevySeriesProcessInput α p).map (stableLevySeriesProcess α p 1) ≠ gaussianReal m v := by
  rw [(stableLevySeriesProcess_marginal_hasLaw α p hα hα2 hp0 hp1 1).map_eq,
    stableLevyProcessMarginal_one]
  exact stableLevyContinuousExponentLaw_not_gaussian α p hα hα2 hp0 hp1 m v

end ProSto.Basics
