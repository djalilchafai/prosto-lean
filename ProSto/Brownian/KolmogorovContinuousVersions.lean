import ProSto.Brownian.KolmogorovUnitModification
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-! The printed continuous-modification uniqueness argument: countable dense
coordinatewise equality becomes simultaneous equality of continuous paths. -/
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology
noncomputable section
namespace ProSto.Brownian

theorem kolcon_continuous_versions_indistinguishable
    {Ω T E : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [SeparableSpace T]
    [TopologicalSpace E] [T2Space E] (P : Measure Ω) (Y Z : T → Ω → E)
    (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hZ : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (heq : ∀ t, Y t =ᵐ[P] Z t) : ∀ᵐ ω ∂P, ∀ t, Y t ω = Z t ω := by
  obtain ⟨S, hSc, hSd⟩ := exists_countable_dense T
  have hS : ∀ᵐ ω ∂P, ∀ t ∈ S, Y t ω = Z t ω :=
    (ae_ball_iff hSc).mpr (fun t _ => heq t)
  filter_upwards [hY, hZ, hS] with ω hYω hZω hSω
  have hclose := Set.EqOn.closure hSω hYω hZω
  exact fun t => hclose (hSd t)

end ProSto.Brownian
