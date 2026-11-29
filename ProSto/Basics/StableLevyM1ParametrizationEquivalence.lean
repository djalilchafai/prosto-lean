import ProSto.Basics.StableLevyM1FiniteOrderNet

/-! Any two genuine ordered parametrizations of the same completed graph
can be aligned by increasing homeomorphisms with arbitrarily small
uniform coordinate error. Flat parameter fibers are fully allowed. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem StableLevyM1Parametrization.uniform_alignment {x : StableLevyJ1Path}
    (p q : StableLevyM1Parametrization x) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : StableLevyJ1TimeChange,∀ t : StableLevyJ1Time,
      dist (p.curve (σ t)).val (q.curve t).val < ε := by
  obtain ⟨S,hS,hnet⟩ := p.finite_order_net ε hε
  obtain ⟨σ,hσ⟩ := p.finite_alignment q S hS
  refine ⟨σ,fun t => ?_⟩
  by_contra h
  obtain ⟨z,hz,hsep⟩ := hnet (q.curve t) (p.curve (σ t)) (by simpa only [dist_comm] using not_lt.mp h)
  rcases hsep with ⟨hqz,hzp⟩ | ⟨hpz,hzq⟩
  · exact not_le_of_gt hzp ((hσ z hz t).2 hqz)
  · exact not_le_of_gt hpz ((hσ z hz t).1 hzq)

def StableLevyM1Parametrization.reparametrize {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (σ : StableLevyJ1TimeChange) : StableLevyM1Parametrization x where
  curve := p.curve ∘ σ
  continuous := p.continuous.comp σ.continuous
  monotone := p.monotone.comp σ.monotone
  surjective := p.surjective.comp σ.surjective

end ProSto.Basics
