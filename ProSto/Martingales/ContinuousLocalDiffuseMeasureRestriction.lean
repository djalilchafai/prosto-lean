import ProSto.Martingales.ContinuousLocalDiffuseKernel

/-! Diffuse cumulative mass depends only on the measure on the actual past
set. This is an exact finite-measure identity, with atom-set measurability
derived from the kernel diagonal lemma. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_measure_atomZero_measurable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MeasurableSet {x | μ {x}=0} := by
  have h := (continuousLocal_kernel_singleton_measurable (Kernel.const Unit μ)).comp
    (measurable_const.prodMk measurable_id : Measurable (fun x : ℝ => ((),x)))
  have hm : Measurable (fun x : ℝ => μ {x}) := by
    convert h using 1 <;> rfl
  exact hm (measurableSet_singleton 0)

 theorem continuousLocal_diffuseMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (continuousLocal_diffuseMeasure μ) := by
  unfold continuousLocal_diffuseMeasure
  infer_instance

 theorem continuousLocal_diffuseMeasure_past_eq (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Set ℝ) (hs : MeasurableSet s)
    (h : μ.restrict s=ν.restrict s) :
    continuousLocal_diffuseMeasure μ s=continuousLocal_diffuseMeasure ν s := by
  have hpoint (x : ℝ) (hx : x ∈ s) : μ {x}=ν {x} := by
    have he := congrArg (fun ρ : Measure ℝ => ρ {x}) h
    have hi : ({x} : Set ℝ) ∩ s={x} := inter_eq_left.mpr (singleton_subset_iff.mpr hx)
    simpa only [Measure.restrict_apply (measurableSet_singleton x),hi] using he
  have hzμ := continuousLocal_measure_atomZero_measurable μ
  have hzν := continuousLocal_measure_atomZero_measurable ν
  have hi : s ∩ {x | μ {x}=0}=s ∩ {x | ν {x}=0} := by
    ext x
    by_cases hx : x ∈ s
    · simp only [mem_inter_iff,mem_ofPred_eq,hpoint x hx]
    · simp only [mem_inter_iff,hx,false_and]
  rw [continuousLocal_diffuseMeasure,continuousLocal_diffuseMeasure,
    Measure.restrict_apply hs,Measure.restrict_apply hs]
  have he := congrArg (fun ρ : Measure ℝ => ρ {x | μ {x}=0}) h
  rw [Measure.restrict_apply hzμ,Measure.restrict_apply hzμ] at he
  simpa only [inter_comm,hi] using he

end
end ProSto.Martingales
