import ProSto.Basics.StableLevyM1GraphFibers
import Mathlib.Topology.Order.Monotone

/-! Generalized inverse of an actual monotone cadlag clock on [0,1].
The infimum construction fills every vertical graph interval, rather
than assuming a continuous graph parametrization as a contract. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyM1MonotoneGraphInverse (x : StableLevyJ1Path) (s : StableLevyJ1Time) : StableLevyJ1Time :=
  sInf {t | s.val ≤ x.val t}

theorem stableLevyM1MonotoneGraphInverse_bounds (x : StableLevyJ1Path)
    (hm : Monotone x.val) (hx0 : x.val 0 = 0) (hx1 : x.val 1 = 1) (s : StableLevyJ1Time) :
    stableLevyM1LeftValue x (stableLevyM1MonotoneGraphInverse x s) ≤ s.val ∧
      s.val ≤ x.val (stableLevyM1MonotoneGraphInverse x s) := by
  let A : Set StableLevyJ1Time := {t | s.val ≤ x.val t}
  let q := sInf A
  have hA : A.Nonempty := ⟨1,by change s.val ≤ x.val 1;rw [hx1];exact s.property.2⟩
  have hsub : A ⊆ Ici q := fun t ht => sInf_le ht
  have hcont : ContinuousWithinAt x.val A q :=
    (continuousWithinAt_Ioi_iff_Ici.mp (x.cadlag.isRightContinuous q)).mono hsub
  have he : x.val q = sInf (x.val '' A) :=
    (hm.monotoneOn A).map_csInf_of_continuousWithinAt hcont hA
  have hmember : s.val ≤ x.val q := by
    rw [he]
    apply le_csInf (hA.image x.val)
    rintro y ⟨t,ht,rfl⟩
    exact ht
  change stableLevyM1LeftValue x q ≤ s.val ∧ s.val ≤ x.val q
  refine ⟨?_,hmember⟩
  by_cases hq : q = 0
  · rw [hq,stableLevyM1LeftValue_zero,hx0]
    exact s.property.1
  · have hpos : 0 < q := lt_of_le_of_ne bot_le (Ne.symm hq)
    haveI : (𝓝[<] q).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    apply le_of_tendsto (x.cadlag.tendsto_nhdsLT_leftLim q)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnot : t ∉ A := fun hta => not_lt_of_ge (sInf_le hta) ht
    exact (not_le.mp hnot).le

end ProSto.Basics
