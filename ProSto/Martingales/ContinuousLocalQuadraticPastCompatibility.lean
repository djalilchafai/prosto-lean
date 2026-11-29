import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation
import ProSto.Martingales.ContinuousLocalStrictPartitionGrid

/-! Actual source quadratic-variation clocks agree on an event whenever
the underlying paths agree up to the specified physical time. This derives
localization compatibility from the actual source mesh limits, rather
than supplying a desired clock-patching contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_actualQV_equal_on_past_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M N A C : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (hC : IsSourceContinuousQuadraticVariation F P N C) (T : ℝ≥0) (E : Set Ω)
    (he : ∀ᵐ ω ∂P, ω ∈ E → ∀ s ≤ T, M s ω=N s ω) :
    ∀ᵐ ω ∂P, ω ∈ E → A T ω=C T ω := by
  classical
  by_cases hT : T=0
  · subst T
    filter_upwards [hA.zero_ae,hC.zero_ae] with ω ha hc
    intro _
    exact ha.trans hc.symm
  · have hTp : (0 : ℝ)<(T : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hT
    let δ := bmvarUniformPartition 0 (T : ℝ) hTp
    have hseq : Tendsto δ atTop (comap intervalPartitionMesh (𝓝 0)) :=
      tendsto_comap_iff.mpr (bmvarUniformPartition_mesh_tendsto 0 (T : ℝ) hTp)
    have hleft (n : ℕ) :
        E.indicator (brownianPartitionQuadraticVariation (fun r => M r.toNNReal) (δ n)) =ᵐ[P]
          E.indicator (brownianPartitionQuadraticVariation (fun r => N r.toNNReal) (δ n)) := by
      filter_upwards [he] with ω hω
      by_cases hωE : ω ∈ E
      · simp only [Set.indicator_of_mem hωE]
        unfold brownianPartitionQuadraticVariation
        apply Finset.sum_congr rfl
        intro i hi
        have hbound (j : ℕ) (hj : j ≤ (δ n).numSteps) : ((δ n).point j).toNNReal ≤ T :=
          (continuousLocal_strictPartitionGrid_mono (δ n) hj).trans_eq
            (continuousLocal_strictPartitionGrid_last (δ n))
        dsimp only
        rw [hω hωE _ (hbound (i+1) (by have := Finset.mem_range.mp hi;omega)),
          hω hωE _ (hbound i (Finset.mem_range.mp hi).le)]
      · simp [hωE]
    have ha := ((hA.mesh_limit T).comp hseq).indicator E
    have hc := ((hC.mesh_limit T).comp hseq).indicator E
    have hsame := tendstoInMeasure_ae_unique ha
      (TendstoInMeasure.congr_left (fun n => (hleft n).symm) hc)
    filter_upwards [hsame] with ω hω
    intro hωE
    simpa only [Set.indicator_of_mem hωE] using hω

end
end ProSto.Martingales
