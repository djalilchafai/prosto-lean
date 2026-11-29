import ProSto.Basics.StableLevyJ1PathSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Compact

/-! A genuine finite-cut oscillation modulus for every compact cadlag
path, derived from its one-sided limits and compactness. This is used to
build measurable finite-step path approximations, not assumed of a limit. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCadlag_local_split_oscillation (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f)
    (c : StableLevyJ1Time) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0,∀ x y : StableLevyJ1Time,dist x c < δ → dist y c < δ →
      ((x < c ∧ y < c) ∨ (c ≤ x ∧ c ≤ y)) → dist (f x) (f y) < ε := by
  obtain ⟨l,hl⟩ := hf.tendsto_nhdsLT c
  obtain ⟨δL,hδL,hL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl (ε/3) (by positivity)
  obtain ⟨δR,hδR,hR⟩ := Metric.continuousWithinAt_iff.mp (hf.isRightContinuous c) (ε/3) (by positivity)
  refine ⟨min δL δR,lt_min hδL hδR,fun x y hx hy hside => ?_⟩
  rcases hside with hside | hside
  · have hxl := hL hside.1 (hx.trans_le (min_le_left _ _))
    have hyl := hL hside.2 (hy.trans_le (min_le_left _ _))
    have htri := dist_triangle (f x) l (f y)
    rw [dist_comm l (f y)] at htri
    linarith
  · have hs (z : StableLevyJ1Time) (hz : c ≤ z) (hd : dist z c < min δL δR) : dist (f z) (f c) < ε/3 := by
      by_cases he : z = c
      · subst z;simp only [dist_self];positivity
      · exact hR (lt_of_le_of_ne hz (Ne.symm he)) (hd.trans_le (min_le_right _ _))
    have hxc := hs x hside.1 hx
    have hyc := hs y hside.2 hy
    have htri := dist_triangle (f x) (f c) (f y)
    rw [dist_comm (f c) (f y)] at htri
    linarith

theorem stableLevyCadlag_finite_cut_modulus (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ S : Finset StableLevyJ1Time,∃ η > 0,∀ a b : StableLevyJ1Time,a ≤ b → dist a b < η →
      (∀ c ∈ S,¬(a < c ∧ c ≤ b)) → dist (f a) (f b) < ε := by
  classical
  choose δ hδ hosc using fun c => stableLevyCadlag_local_split_oscillation f hf c ε hε
  let U : StableLevyJ1Time → Set StableLevyJ1Time := fun c => Metric.ball c (δ c)
  have hcover : (univ : Set StableLevyJ1Time) ⊆ ⋃ c,U c := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hδ x)⟩
  obtain ⟨S,hS⟩ := (isCompact_univ : IsCompact (univ : Set StableLevyJ1Time)).elim_finite_subcover U
    (fun c => Metric.isOpen_ball) hcover
  have hcoverS : (univ : Set StableLevyJ1Time) ⊆ ⋃ c : S,U c.val := by
    intro x hx
    obtain ⟨c,hc,hxc⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,hxc⟩
  obtain ⟨η,hη,hηcover⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (univ : Set StableLevyJ1Time))
    (fun c : S => Metric.isOpen_ball) hcoverS
  refine ⟨S,η,hη,fun a b hab hd hcut => ?_⟩
  obtain ⟨c,hc⟩ := hηcover a (mem_univ a)
  have hac : dist a c.val < δ c.val := hc (Metric.mem_ball_self hη)
  have hbc : dist b c.val < δ c.val := hc (show b ∈ Metric.ball a η from by simpa only [Metric.mem_ball,dist_comm] using hd)
  apply hosc c.val a b hac hbc
  by_cases hbcOrder : b < c.val
  · exact Or.inl ⟨hab.trans_lt hbcOrder,hbcOrder⟩
  · have hcb : c.val ≤ b := not_lt.mp hbcOrder
    have hca : c.val ≤ a := by
      by_contra hh
      exact hcut c.val c.property ⟨not_le.mp hh,hcb⟩
    exact Or.inr ⟨hca,hca.trans hab⟩

end ProSto.Basics
