import ProSto.Basics.StableLevyJ1ExplicitJumpBoundary
import ProSto.Basics.StableLevyJ1KnotTimeChange

/-! A single actual jump depends continuously in J1 on its interior jump
time and its mark. The time change is explicitly constructed. Endpoint
jump times remain in the total path definition but are not silently
included in this interior continuity assertion. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1SingleJump (r : StableLevyJ1Time) (z : ℝ) : StableLevyJ1Path :=
  ⟨fun t => z*stableLevyJ1CutJump r t,(stableLevyJ1CutJump_isCadlag r).const_smul z⟩

theorem stableLevyJ1KnotTimeChange_cut (r s : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < s) (hs1 : s < 1) (t : StableLevyJ1Time) :
    stableLevyJ1CutJump ⟨s,hs0.le,hs1.le⟩ (stableLevyJ1KnotTimeChange r s hr0 hr1 hs0 hs1 t) =
      stableLevyJ1CutJump ⟨r,hr0.le,hr1.le⟩ t := by
  let σ := stableLevyJ1KnotTimeChange r s hr0 hr1 hs0 hs1
  have hk : σ ⟨r,hr0.le,hr1.le⟩ = ⟨s,hs0.le,hs1.le⟩ :=
    Subtype.ext (stableLevyJ1KnotTimeChange_apply r s hr0 hr1 hs0 hs1)
  change stableLevyJ1CutJump ⟨s,hs0.le,hs1.le⟩ (σ t) = _
  rw [← hk]
  simp only [stableLevyJ1CutJump,OrderIso.lt_iff_lt]

theorem stableLevyJ1SingleJump_edist_bound (r s : StableLevyJ1Time) (z w : ℝ)
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) :
    edist (stableLevyJ1SingleJump s w) (stableLevyJ1SingleJump r z) ≤
      max (ENNReal.ofReal |(s : ℝ)-(r : ℝ)|) (edist w z) := by
  let σ := stableLevyJ1KnotTimeChange r s hr0 hr1 hs0 hs1
  apply (stableLevyJ1EDist_le_cost _ _ σ).trans
  apply max_le_max (stableLevyJ1KnotTimeChange_time_error r s hr0 hr1 hs0 hs1)
  apply iSup_le
  intro t
  change edist (w*stableLevyJ1CutJump s (σ t)) (z*stableLevyJ1CutJump r t) ≤ edist w z
  have he := stableLevyJ1KnotTimeChange_cut r s hr0 hr1 hs0 hs1 t
  have hr : (⟨(r : ℝ),hr0.le,hr1.le⟩ : StableLevyJ1Time) = r := Subtype.ext rfl
  have hs : (⟨(s : ℝ),hs0.le,hs1.le⟩ : StableLevyJ1Time) = s := Subtype.ext rfl
  rw [hr,hs] at he
  rw [he]
  by_cases ht : t < r
  · simp only [stableLevyJ1CutJump,ite_eq_left ht,MulZeroClass.mul_zero,edist_self]
    exact bot_le
  · simp only [stableLevyJ1CutJump,ite_eq_right ht,MulOneClass.mul_one]
    exact le_rfl

theorem stableLevyJ1SingleJump_tendsto (r : ℕ → StableLevyJ1Time) (z : ℕ → ℝ)
    (r₀ : StableLevyJ1Time) (z₀ : ℝ) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hr : Tendsto r atTop (𝓝 r₀)) (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => stableLevyJ1SingleJump (r n) (z n)) atTop (𝓝 (stableLevyJ1SingleJump r₀ z₀)) := by
  have hrR : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (r₀ : ℝ)) := continuous_subtype_val.continuousAt.tendsto.comp hr
  have hc : Tendsto (fun n => ENNReal.ofReal |(r n : ℝ)-(r₀ : ℝ)|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self,abs_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hrR.sub_const (r₀ : ℝ)).abs
  have hm : Tendsto (fun n => edist (z n) z₀) atTop (𝓝 0) := by
    simpa only [edist_self] using hz.edist (tendsto_const_nhds (x := z₀))
  have hmax : Tendsto (fun n => max (ENNReal.ofReal |(r n : ℝ)-(r₀ : ℝ)|) (edist (z n) z₀)) atTop (𝓝 0) := by
    simpa only [max_self] using hc.max hm
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hr).1 0 hr0,(tendsto_order.mp hr).2 1 hr1,
    (tendsto_order.mp hmax).2 ε hε] with n hn0 hn1 hn
  exact (stableLevyJ1SingleJump_edist_bound r₀ (r n) z₀ (z n) hr0 hr1 hn0 hn1).trans_lt hn

end ProSto.Basics
