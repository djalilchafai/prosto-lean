import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap

/-! Measurable removal of point atoms from finite real kernels. These are
actual measure operations, intended for a causal continuous-clock
regularization; they do not assert any martingale bracket exists. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_diffuseMeasure (μ : Measure ℝ) : Measure ℝ :=
  μ.restrict {x | μ {x}=0}

 theorem continuousLocal_diffuseMeasure_noAtoms (μ : Measure ℝ) :
    NullSingletonClass (continuousLocal_diffuseMeasure μ) := by
  constructor
  intro x
  rw [continuousLocal_diffuseMeasure,Measure.restrict_apply (measurableSet_singleton x)]
  by_cases hx : μ {x}=0
  · exact measure_mono_null inter_subset_left hx
  · have he : ({x} : Set ℝ) ∩ {y | μ {y}=0} = ∅ := by
      ext y
      simp only [mem_inter_iff,mem_singleton_iff,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      intro hy
      simpa only [hy] using hx
    rw [he,measure_empty]

 theorem continuousLocal_kernel_singleton_measurable {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsFiniteKernel κ] :
    Measurable (fun p : Ω × ℝ => κ p.1 {p.2}) := by
  let η : Kernel (Ω × ℝ) ℝ := κ.comap Prod.fst measurable_fst
  have hm : MeasurableSet {p : (Ω × ℝ) × ℝ | p.1.2=p.2} :=
    measurableSet_eq_fun measurable_fst.snd measurable_snd
  have hh := Kernel.measurable_kernel_prodMk_left (κ := η) hm
  convert hh using 1
  funext p
  simp only [η,Kernel.comap_apply]
  congr 1
  ext x
  simp only [mem_preimage,mem_ofPred_eq,mem_singleton_iff]
  exact eq_comm

 theorem continuousLocal_diffuseKernel_apply_measurable {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsFiniteKernel κ] (s : Set ℝ) (hs : MeasurableSet s) :
    Measurable (fun ω => continuousLocal_diffuseMeasure (κ ω) s) := by
  have hAtom := continuousLocal_kernel_singleton_measurable κ
  have hz : MeasurableSet {p : Ω × ℝ | κ p.1 {p.2}=0} :=
    hAtom (measurableSet_singleton 0)
  have hs' : MeasurableSet {p : Ω × ℝ | p.2 ∈ s ∧ κ p.1 {p.2}=0} :=
    (measurable_snd hs).inter hz
  have hi : Measurable (fun p : Ω × ℝ =>
      {p : Ω × ℝ | p.2 ∈ s ∧ κ p.1 {p.2}=0}.indicator (fun _ => (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hs'
  have hh := hi.lintegral_kernel_prod_right' (κ := κ)
  convert hh using 1
  funext ω
  rw [continuousLocal_diffuseMeasure,Measure.restrict_apply hs]
  have he : (fun x : ℝ => {p : Ω × ℝ | p.2 ∈ s ∧ κ p.1 {p.2}=0}.indicator
      (fun _ => (1 : ℝ≥0∞)) (ω,x))=
      (s ∩ {x | κ ω {x}=0}).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    rfl
  rw [he,lintegral_indicator]
  · simp
  · exact hs.inter (hAtom.comp (measurable_const.prodMk measurable_id) (measurableSet_singleton 0))

end
end ProSto.Martingales
