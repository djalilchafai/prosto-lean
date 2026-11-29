import ProSto.Basics.StableLevyJ1CadlagGridConvergence
import ProSto.Basics.StableLevyJ1GridValuePaths
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Bases

/-! Separability of the genuine J1 metric and measurable actual trajectory
maps from measurable coordinates. Both follow from the proved fixed-grid
approximations and continuous finite value maps. No Polishness, completion,
or general cylindrical=Borel identity is assumed here. -/
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

instance stableLevyJ1Path_separableSpace : SeparableSpace StableLevyJ1Path := by
  let S : Set StableLevyJ1Path := ⋃ n : ℕ,range (stableLevyJ1GridValuePath n)
  have hs : IsSeparable S := IsSeparable.iUnion (fun n => isSeparable_range (stableLevyJ1GridValuePath_continuous n))
  have hd : Dense S := by
    intro x
    apply mem_closure_of_tendsto (stableLevyJ1Path_grid_tendsto x)
    exact Eventually.of_forall (fun n => mem_iUnion.mpr ⟨n,⟨fun j => x.val (stableLevyJ1UniformGridPoint n j),
      (stableLevyJ1GridStep_eq_value_path n x.val).symm⟩⟩)
  exact hd.isSeparable_iff.mp hs

theorem stableLevyJ1Path_measurable_of_coordinates {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StableLevyJ1Path) (hm : ∀ t : StableLevyJ1Time,Measurable (fun ω => (F ω).val t)) :
    Measurable F := by
  have hfn (n : ℕ) : Measurable (fun ω => stableLevyJ1GridStepPath n (F ω).val) := by
    have he : (fun ω => stableLevyJ1GridStepPath n (F ω).val) =
        fun ω => stableLevyJ1GridValuePath n (fun j => (F ω).val (stableLevyJ1UniformGridPoint n j)) := by
      funext ω
      exact stableLevyJ1GridStep_eq_value_path n (F ω).val
    rw [he]
    exact (stableLevyJ1GridValuePath_continuous n).measurable.comp (measurable_pi_iff.mpr (fun j => hm _))
  exact measurable_of_tendsto_metrizable hfn (tendsto_pi_nhds.mpr (fun ω => stableLevyJ1Path_grid_tendsto (F ω)))

end ProSto.Basics
