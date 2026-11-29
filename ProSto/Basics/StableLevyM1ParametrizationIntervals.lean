import ProSto.Basics.StableLevyM1CompletedGraphCompact
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Ordered subarc control for genuine completed-graph parametrizations.
Graph points between two parameter values have preimages in that same
parameter interval, yielding a genuine small-diameter graph bound. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem StableLevyM1Parametrization.interval_preimage {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (a b : StableLevyJ1Time) (hab : a ≤ b)
    (q : StableLevyM1CompletedGraph x) (hq : p.curve a ≤ q ∧ q ≤ p.curve b) :
    ∃ t ∈ Icc a b,p.curve t = q := by
  obtain ⟨t,ht⟩ := p.surjective q
  by_cases hta : t < a
  · refine ⟨a,⟨le_rfl,hab⟩,?_⟩
    have he : q ≤ p.curve a := ht ▸ p.monotone hta.le
    exact le_antisymm hq.1 he
  · by_cases hbt : b < t
    · refine ⟨b,⟨hab,le_rfl⟩,?_⟩
      have he : p.curve b ≤ q := ht ▸ p.monotone hbt.le
      exact le_antisymm he hq.2
    · exact ⟨t,⟨not_lt.mp hta,not_lt.mp hbt⟩,ht⟩

theorem StableLevyM1Parametrization.small_interval_diameter {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0,∀ a b : StableLevyJ1Time,a ≤ b → dist a b < δ →
      ∀ q r : StableLevyM1CompletedGraph x,
        (p.curve a ≤ q ∧ q ≤ p.curve b) → (p.curve a ≤ r ∧ r ≤ p.curve b) → dist q.val r.val < ε := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous p.continuous) ε hε
  refine ⟨δ,hδ,fun a b hab hdist q r hq hr => ?_⟩
  obtain ⟨s,hs,heq⟩ := p.interval_preimage a b hab q hq
  obtain ⟨t,ht,her⟩ := p.interval_preimage a b hab r hr
  have hb : dist s t ≤ dist a b := by
    simp only [Subtype.dist_eq,Real.dist_eq]
    have ha : a.val ≤ b.val := hab
    rw [abs_sub_comm a.val,abs_of_nonneg (sub_nonneg.mpr ha)]
    apply abs_le.mpr
    have hsa : a.val ≤ s.val := hs.1
    have hsb : s.val ≤ b.val := hs.2
    have hta : a.val ≤ t.val := ht.1
    have htb : t.val ≤ b.val := ht.2
    constructor <;> linarith
  rw [← heq,← her]
  exact hmod (hb.trans_lt hdist)

theorem StableLevyM1Parametrization.initial_le {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1CompletedGraph x) : p.curve 0 ≤ q := by
  obtain ⟨t,rfl⟩ := p.surjective q
  exact p.monotone bot_le

theorem StableLevyM1Parametrization.le_terminal {x : StableLevyJ1Path}
    (p : StableLevyM1Parametrization x) (q : StableLevyM1CompletedGraph x) : q ≤ p.curve 1 := by
  obtain ⟨t,rfl⟩ := p.surjective q
  exact p.monotone (show t ≤ 1 from t.property.2)

theorem StableLevyM1Parametrization.initial_eq {x : StableLevyJ1Path}
    (p q : StableLevyM1Parametrization x) : p.curve 0 = q.curve 0 :=
  le_antisymm (p.initial_le _) (q.initial_le _)

theorem StableLevyM1Parametrization.terminal_eq {x : StableLevyJ1Path}
    (p q : StableLevyM1Parametrization x) : p.curve 1 = q.curve 1 :=
  le_antisymm (q.le_terminal _) (p.le_terminal _)

end ProSto.Basics
