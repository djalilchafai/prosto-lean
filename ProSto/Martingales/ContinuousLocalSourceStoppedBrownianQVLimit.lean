import ProSto.Martingales.ContinuousLocalSourceStoppedBrownianQV
import ProSto.Brownian.VectorTimeInversionSourceCoordinates
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Full physical mesh convergence for the stopped Brownian quadratic
variation, derived from actual Gaussian increment data. It includes the
zero clock and partitions straddling or lying beyond the stopping time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousSourceStoppedBrownian_QV_L2 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (c T : ℝ≥0) :
    Tendsto (fun δ : IntervalPartition 0 (T : ℝ) => eLpNorm
      (fun ω => brownianPartitionQuadraticVariation (fun r => B (min r.toNNReal c)) δ ω-
        (min T c : ℝ≥0)) 2 P) (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
  let error := fun (δ : IntervalPartition 0 (T : ℝ)) ω =>
    brownianPartitionQuadraticVariation (fun r => B (min r.toNNReal c)) δ ω-(min T c : ℝ≥0)
  have hm (δ : IntervalPartition 0 (T : ℝ)) : MemLp (error δ) 2 P :=
    (continuousSourceStoppedBrownian_QV_data hB c T δ).1
  have ht : Tendsto (fun δ : IntervalPartition 0 (T : ℝ) => ∫ ω, (error δ ω)^2 ∂P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
    have hx : Tendsto (intervalPartitionMesh (u := 0) (v := (T : ℝ)))
        (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := tendsto_comap
    have hb : Tendsto (fun δ : IntervalPartition 0 (T : ℝ) =>
        2*intervalPartitionMesh δ*(min T c : ℝ≥0)) (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
      simpa only [mul_assoc,mul_zero,zero_mul] using (hx.mul_const ((min T c : ℝ≥0) : ℝ)).const_mul 2
    exact squeeze_zero (fun δ => integral_nonneg (fun ω => sq_nonneg _))
      (fun δ => (continuousSourceStoppedBrownian_QV_data hB c T δ).2) hb
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have he (δ : IntervalPartition 0 (T : ℝ)) : lpNorm (error δ) 2 P=
      Real.sqrt (∫ ω, (error δ ω)^2 ∂P) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hm δ).aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat,Real.sqrt_eq_rpow,sq_abs]
  have hl : Tendsto (fun δ => lpNorm (error δ) 2 P)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := by
    simpa only [Function.comp_def,he,Real.sqrt_zero] using hs
  have ho := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
  change Tendsto (fun δ => eLpNorm (error δ) 2 P) _ _
  simpa only [Function.comp_def,ofReal_lpNorm (hm _),ENNReal.ofReal_zero] using ho

lemma continuousSourceStoppedBrownian_actual_QV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsSourceFilteredBrownian 1 P F B) (c T : ℝ≥0) :
    TendstoInMeasure P
      (fun δ : IntervalPartition 0 (T : ℝ) => brownianPartitionQuadraticVariation
        (fun r ω => continuousSourceStoppedBrownian B c r.toNNReal ω) δ)
      (comap intervalPartitionMesh (𝓝 0)) (continuousSourceStoppedBrownianClock c T) := by
  have hScalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae (0 : Fin 1)
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
    (continuousSourceStoppedBrownian_QV_L2 hScalar c T)

end
end ProSto.Martingales
