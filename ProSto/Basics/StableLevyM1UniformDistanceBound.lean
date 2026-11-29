import ProSto.Basics.StableLevyM1JointApproximationClock

/-! Actual uniform path bounds imply the same bound in genuine ordered
M1 distance. Shared graph parametrizations are constructed from both
paths' finite approximations; they are not assumed. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1EDist_uniform_bound (x y : StableLevyJ1Path) (ε : ℝ)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) : stableLevyM1EDist x y ≤ ENNReal.ofReal ε := by
  obtain ⟨d⟩ := stableLevyM1ApproximationData_nonempty x
  obtain ⟨e⟩ := stableLevyM1ApproximationData_nonempty y
  obtain ⟨u,hu0,hu1,hcoverX,hcoverY⟩ := stableLevyM1_joint_approximation_clock d e
  let p := d.parametrization u hu0 hu1 hcoverX
  let q := e.parametrization u hu0 hu1 hcoverY
  apply (stableLevyM1EDist_le_cost p q).trans
  apply iSup_le
  intro t
  change edist (stableLevyM1GraphCurve x u t).val (stableLevyM1GraphCurve y u t).val ≤ _
  rw [Prod.edist_eq]
  change max (edist (stableLevyM1GraphClock u t) (stableLevyM1GraphClock u t))
    (edist (stableLevyM1GraphFiberPoint x _ _).val.2 (stableLevyM1GraphFiberPoint y _ _).val.2) ≤ _
  rw [edist_self,zero_max,edist_dist]
  exact ENNReal.ofReal_le_ofReal (stableLevyM1GraphFiberPoint_dist_bound x y ε hb _ _)

theorem stableLevyM1_dist_uniform_bound (x y : StableLevyJ1Path) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) : dist (stableLevyM1PathOfJ1 x) (stableLevyM1PathOfJ1 y) ≤ ε := by
  change (stableLevyM1EDist x y).toReal ≤ ε
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (stableLevyM1EDist_uniform_bound x y ε hb)
  simpa only [ENNReal.toReal_ofReal hε] using hh

end ProSto.Basics
