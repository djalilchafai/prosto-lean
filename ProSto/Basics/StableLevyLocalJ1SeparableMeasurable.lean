import ProSto.Basics.StableLevyLocalJ1StoppedContinuity

/-! Separability and measurable actual half-line trajectory maps follow
from continuous stopped extensions and the uniform stopping error. No
cylindrical=Borel identification or target weak-limit contract is assumed. -/
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

instance stableLevyLocalJ1Path_separableSpace : SeparableSpace StableLevyLocalJ1Path := by
  let S : Set StableLevyLocalJ1Path := ⋃ m : ℕ,range
    (stableLevyLocalJ1StoppedExtension ((m : ℝ≥0)+1) (by positivity))
  have hs : IsSeparable S := IsSeparable.iUnion (fun m => isSeparable_range
    (stableLevyLocalJ1StoppedExtension_continuous ((m : ℝ≥0)+1) (by positivity)))
  have hd : Dense S := by
    intro x
    apply mem_closure_of_tendsto (stableLevyLocalJ1_stopped_tendsto x)
    exact Eventually.of_forall (fun m => mem_iUnion.mpr ⟨m,
      ⟨stableLevyLocalJ1Restriction x ((m : ℝ≥0)+1),rfl⟩⟩)
  exact hd.isSeparable_iff.mp hs

theorem stableLevyLocalJ1Path_measurable_of_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StableLevyLocalJ1Path) (hm : ∀ t : ℝ≥0,Measurable (fun ω => (F ω).val t)) :
    Measurable F := by
  have hf (m : ℕ) : Measurable (fun ω => stableLevyLocalJ1StoppedExtension ((m : ℝ≥0)+1)
      (by positivity) (stableLevyLocalJ1Restriction (F ω) ((m : ℝ≥0)+1))) := by
    apply (stableLevyLocalJ1StoppedExtension_continuous _ _).measurable.comp
    apply stableLevyJ1Path_measurable_of_coordinates
    intro t
    exact hm _
  exact measurable_of_tendsto_metrizable hf
    (tendsto_pi_nhds.mpr (fun ω => stableLevyLocalJ1_stopped_tendsto (F ω)))

end ProSto.Basics
