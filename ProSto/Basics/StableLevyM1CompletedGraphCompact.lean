import ProSto.Basics.StableLevyM1CadlagParametrizationExists

/-! Compactness of the actual completed graph follows from the derived
continuous onto ordered parametrization. It is not supplied as a graph
contract, and includes the entire terminal vertical segment. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1GraphSet_isCompact (x : StableLevyJ1Path) : IsCompact (stableLevyM1GraphSet x) := by
  obtain ⟨p⟩ := stableLevyM1Parametrization_nonempty x
  have he : stableLevyM1GraphSet x = range (fun s => (p.curve s).val) := by
    apply Set.ext
    intro q
    constructor
    · intro hq
      obtain ⟨s,hs⟩ := p.surjective ⟨q,hq⟩
      exact ⟨s,congrArg StableLevyM1CompletedGraph.val hs⟩
    · rintro ⟨s,rfl⟩
      exact (p.curve s).property
  rw [he]
  exact isCompact_range p.continuous

theorem stableLevyM1GraphSet_isClosed (x : StableLevyJ1Path) : IsClosed (stableLevyM1GraphSet x) :=
  (stableLevyM1GraphSet_isCompact x).isClosed

end ProSto.Basics
