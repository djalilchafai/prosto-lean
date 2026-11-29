import ProSto.Basics.StableLevyCanonicalProcessModel
import ProSto.Basics.StableLevyNonGaussianLaw

/-! The actual time-one law of the constructed càdlàg Lévy process is
exactly the constructed asymmetric stable law and is genuinely non-Gaussian. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyProcessMarginal_one (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevyProcessMarginal α p hα hα2 hp0 hp1 1 =
      (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) := by
  apply Measure.ext_of_charFun
  funext θ
  rw [stableLevyProcessMarginal_characteristic,stableLevyContinuousExponentLaw_characteristic]
  norm_num

theorem stableLevyCanonicalProcess_hasLaw_one (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    HasLaw (stableLevyCanonicalProcess α p hα hα2 hp0 hp1 1)
      (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ)
      (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) := by
  have h := stableLevyCadlagProcess_hasLaw α p hα hα2 hp0 hp1 _ stableLevyCanonicalDenseTimes_zero
    stableLevyCanonicalDenseTimes_dense 1
  rw [stableLevyProcessMarginal_one] at h
  exact h

theorem stableLevyCanonicalProcess_time_one_not_gaussian (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (v : ℝ≥0) :
    (stableLevyCanonicalLaw α p hα hα2 hp0 hp1).map (stableLevyCanonicalProcess α p hα hα2 hp0 hp1 1) ≠
      gaussianReal m v := by
  rw [(stableLevyCanonicalProcess_hasLaw_one α p hα hα2 hp0 hp1).map_eq]
  exact stableLevyContinuousExponentLaw_not_gaussian α p hα hα2 hp0 hp1 m v

end ProSto.Basics
