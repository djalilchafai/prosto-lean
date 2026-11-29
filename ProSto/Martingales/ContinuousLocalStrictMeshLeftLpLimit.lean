import ProSto.Martingales.ContinuousLocalStrictPartitionLeftLp
import ProSto.Martingales.ContinuousLocalClampedPhysicalDyadicGrid
import ProSto.Martingales.ContinuousLocalAllFineGridEnergyComparison

/-! The full original strict-mesh filter converges to the already derived
compact L2 completion. The completion-identification hypothesis here is an
internal transport interface; primitive source wrappers derive it from the
constructed adapted process, rather than assume a desired mesh limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

 theorem continuousLocal_strictMeshLeftLp_limit (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (J : ℕ) (T : ℝ≥0)
    (hT : T ≤ (J : ℝ≥0)) (R : Ω → ℝ) (hR2 : MemLp R 2 P)
    (he : R =ᵐ[P] fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc J :
      Ω → C(Icc (0 : ℝ≥0) (J : ℝ≥0),ℝ)) ω ⟨T,⟨bot_le,hT⟩⟩) :
    Tendsto (fun δ : IntervalPartition 0 (T : ℝ) => continuousLocal_strictPartitionLeftLp hM K hK hbM δ)
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 (hR2.toLp R)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨γ,hγ,hcompare⟩ := continuousLocal_allFineGrid_energy_comparison hM K hK hbM hc T
    ((ε/2)^2) (by positivity)
  have hm : Tendsto (intervalPartitionMesh (u := 0) (v := (T : ℝ)))
      (comap intervalPartitionMesh (𝓝 0)) (𝓝 0) := tendsto_comap
  filter_upwards [hm.eventually (eventually_lt_nhds hγ)] with δ hδ
  let Z := continuousLocal_strictPartitionLeftLp hM K hK hbM δ
  let I := continuousLocal_physicalFixedLeftLp hM K hK hbM J T
  have hp : Tendsto (fun n : ℕ => 1/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  have hdist : ∀ᶠ n : ℕ in atTop, dist Z (I n)<ε/2 := by
    filter_upwards [hp.eventually (eventually_lt_nhds hγ)] with n hn
    have hE := hcompare (continuousLocal_strictPartitionGrid δ) (continuousLocal_clampedPhysicalGrid T n)
      δ.numSteps (J*(2 : ℕ)^n) (continuousLocal_strictPartitionGrid_mono δ)
      (continuousLocal_clampedPhysicalGrid_mono T n) (continuousLocal_strictPartitionGrid_zero δ)
      (continuousLocal_clampedPhysicalGrid_zero T n) (continuousLocal_strictPartitionGrid_last δ)
      (continuousLocal_clampedPhysicalGrid_last T J n hT)
      (fun j hj => (continuousLocal_strictPartitionGrid_step δ j hj).trans hδ.le)
      (fun j hj => (continuousLocal_clampedPhysicalGrid_step T n j).trans hn.le)
    have hid : continuousLocal_gridTransform M (continuousLocal_clampedPhysicalGrid T n)
        (fun i => M (continuousLocal_clampedPhysicalGrid T n i)) (J*(2 : ℕ)^n)=
        continuousLocal_physicalLeftProcess M J n T :=
      funext (continuousLocal_clampedPhysicalGrid_left_transform M T J n)
    rw [hid] at hE
    change (∫ ω, (continuousLocal_strictPartitionLeftSum M δ ω-
      continuousLocal_physicalLeftProcess M J n T ω)^2 ∂P)<(ε/2)^2 at hE
    rw [continuousLocal_real_L2_distance_square P _ _
      (continuousLocal_strictPartitionLeft_memLp_two hM K hK hbM δ)
      (continuousLocal_physicalLeftProcess_memLp_two hM K hK hbM J n T)] at hE
    change dist Z (I n)^2<(ε/2)^2 at hE
    nlinarith [dist_nonneg (x := Z) (y := I n)]
  have hI : Tendsto I atTop (𝓝 (hR2.toLp R)) :=
    continuousLocal_physicalFixedLeftLp_tendsto hM K hK hbM hc J T hT R hR2 he
  have hl : Tendsto (fun n => dist Z (I n)) atTop (𝓝 (dist Z (hR2.toLp R))) :=
    tendsto_const_nhds.dist hI
  have hle : dist Z (hR2.toLp R) ≤ ε/2 := le_of_tendsto hl (hdist.mono (fun n hn => hn.le))
  exact hle.trans_lt (by linarith)

end
end ProSto.Martingales
