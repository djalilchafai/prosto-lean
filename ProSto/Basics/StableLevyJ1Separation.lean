import ProSto.Basics.StableLevyJ1ExtendedDistance
import Mathlib.Topology.Order.Cadlag

/-! Zero Skorokhod J1 distance separates right-continuous trajectories,
including the terminal value at time one. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1EDist_eq_zero_terminal (f g : StableLevyJ1Time → ℝ)
    (hz : stableLevyJ1EDist f g = 0) : f 1 = g 1 := by
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  change edist (f 1) (g 1) ≤ (0 : ℝ≥0∞)
  rw [← hz]
  apply le_iInf
  intro σ
  have hσ : σ (1 : StableLevyJ1Time) = 1 := by
    change σ ⊤ = ⊤
    exact σ.map_top
  simpa only [hσ] using stableLevyJ1Cost_space_le f g σ 1

theorem stableLevyJ1EDist_eq_zero_rightContinuous (f g : StableLevyJ1Time → ℝ)
    (hf : IsRightContinuous f) (hg : IsRightContinuous g)
    (hz : stableLevyJ1EDist f g = 0) : f = g := by
  funext t
  by_cases ht : t = 1
  · subst t
    exact stableLevyJ1EDist_eq_zero_terminal f g hz
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => ht (Subtype.ext he))
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨δf,hδf,hfδ⟩ := Metric.continuousWithinAt_iff.mp (hf t) (ε/3) (by positivity)
  obtain ⟨δg,hδg,hgδ⟩ := Metric.continuousWithinAt_iff.mp (hg t) (ε/3) (by positivity)
  have hδ : 0 < min δf δg := lt_min hδf hδg
  have hb : (t : ℝ) < min 1 ((t : ℝ)+min δf δg/4) :=
    lt_min ht1 (by linarith)
  obtain ⟨r,htr,hrb⟩ := exists_between hb
  let u : StableLevyJ1Time := ⟨r,by constructor;linarith [t.property.1];exact (hrb.trans_le (min_le_left _ _)).le⟩
  have hrδ : r-(t : ℝ) < min δf δg/4 := by
    have := hrb.trans_le (min_le_right _ _)
    linarith
  let ρ : ℝ := min ((r-(t : ℝ))/2) (min (δf/4) (ε/3))
  have hρ : 0 < ρ := lt_min (by linarith) (lt_min (by positivity) (by positivity))
  obtain ⟨σ,hσ⟩ := (stableLevyJ1EDist_lt_iff f g (ENNReal.ofReal ρ)).mp
    (by rw [hz];exact ENNReal.ofReal_pos.mpr hρ)
  have htime : |((σ u : StableLevyJ1Time) : ℝ)-r| < ρ := by
    have hh := edist_lt_ofReal.mp ((stableLevyJ1Cost_time_le f g σ u).trans_lt hσ)
    simpa only [Subtype.dist_eq,Real.dist_eq,u] using hh
  have hspace : dist (f (σ u)) (g u) < ρ :=
    edist_lt_ofReal.mp ((stableLevyJ1Cost_space_le f g σ u).trans_lt hσ)
  have hρr : ρ ≤ (r-(t : ℝ))/2 := min_le_left _ _
  have hρδ : ρ ≤ δf/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε/3 := (min_le_right _ _).trans (min_le_right _ _)
  have hσt : t < σ u := by
    change (t : ℝ) < ((σ u : StableLevyJ1Time) : ℝ)
    have := (abs_lt.mp htime).1
    linarith
  have hσclose : dist (σ u) t < δf := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr (show (t : ℝ) < (σ u : ℝ) from hσt))]
    have := (abs_lt.mp htime).2
    have := min_le_left δf δg
    linarith
  have huclose : dist u t < δg := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_pos (show 0 < (u : ℝ)-(t : ℝ) by exact sub_pos.mpr htr)]
    have := min_le_right δf δg
    change r-(t : ℝ) < δg
    linarith
  have hfu := hfδ hσt hσclose
  have hgu := hgδ (show t < u from htr) huclose
  have htri := (dist_triangle (f t) (f (σ u)) (g t)).trans
    (add_le_add le_rfl (dist_triangle (f (σ u)) (g u) (g t)))
  rw [dist_comm (f t) (f (σ u))] at htri
  linarith

end ProSto.Basics
