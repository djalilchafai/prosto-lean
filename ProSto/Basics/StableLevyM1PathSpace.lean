import ProSto.Basics.StableLevyM1Separation

/-! Actual real cadlag paths with the genuine ordered completed-graph M1
metric and its Borel sigma algebra. Finiteness follows from actual compact
cadlag bounds; separation and the triangle inequality are already derived. -/
open Set Filter Function
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1EDist_lt_top (x y : StableLevyJ1Path) : stableLevyM1EDist x y < ⊤ := by
  obtain ⟨p⟩ := stableLevyM1Parametrization_nonempty x
  obtain ⟨q⟩ := stableLevyM1Parametrization_nonempty y
  obtain ⟨C,hC,hx⟩ := stableLevyM1Graph_bounded x
  obtain ⟨D,hD,hy⟩ := stableLevyM1Graph_bounded y
  apply lt_of_le_of_lt (stableLevyM1EDist_le_cost p q)
  apply lt_of_le_of_lt (b := ENNReal.ofReal (max 1 (C+D))) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro t
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.dist_eq]
  apply max_le
  · apply (show dist (p.curve t).val.1 (q.curve t).val.1 ≤ 1 from ?_).trans (le_max_left _ _)
    rw [Subtype.dist_eq,Real.dist_eq]
    apply abs_le.mpr
    constructor <;> linarith [(p.curve t).val.1.property.1,(p.curve t).val.1.property.2,
      (q.curve t).val.1.property.1,(q.curve t).val.1.property.2]
  · apply (dist_le_norm_add_norm _ _).trans
    apply (add_le_add (hx (p.curve t)) (hy (q.curve t))).trans (le_max_right _ _)

structure StableLevyM1Path where
  path : StableLevyJ1Path

@[ext] theorem StableLevyM1Path.ext {x y : StableLevyM1Path} (h : x.path = y.path) : x = y := by
  cases x;cases y;cases h;rfl

instance : EMetricSpace StableLevyM1Path where
  edist x y := stableLevyM1EDist x.path y.path
  edist_self x := stableLevyM1EDist_self x.path
  edist_comm x y := stableLevyM1EDist_comm x.path y.path
  edist_triangle x y z := stableLevyM1EDist_triangle x.path y.path z.path
  eq_of_edist_eq_zero := fun h => StableLevyM1Path.ext (stableLevyM1EDist_eq_zero _ _ h)

instance stableLevyM1Path_metricSpace : MetricSpace StableLevyM1Path :=
  EMetricSpace.toMetricSpace (fun x y => (stableLevyM1EDist_lt_top x.path y.path).ne)

instance : MeasurableSpace StableLevyM1Path := borel _
instance : BorelSpace StableLevyM1Path := ⟨rfl⟩

def stableLevyM1PathOfJ1 (x : StableLevyJ1Path) : StableLevyM1Path := ⟨x⟩

theorem stableLevyM1Path_edist_def (x y : StableLevyM1Path) : edist x y = stableLevyM1EDist x.path y.path := rfl

end ProSto.Basics
