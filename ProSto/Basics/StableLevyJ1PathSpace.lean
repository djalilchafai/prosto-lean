import ProSto.Basics.StableLevyJ1Separation

/-! Càdlàg paths on the unit interval with the genuine J1 extended metric.
The topology uses increasing homeomorphisms of the time interval; no
pointwise or cylindrical topology is substituted for trajectory topology. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

structure StableLevyJ1Path where
  val : StableLevyJ1Time → ℝ
  cadlag : IsCadlag val

@[ext] theorem StableLevyJ1Path.ext {x y : StableLevyJ1Path} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance stableLevyJ1Path_emetricSpace : EMetricSpace StableLevyJ1Path where
  edist x y := stableLevyJ1EDist x.val y.val
  edist_self x := stableLevyJ1EDist_self x.val
  edist_comm x y := stableLevyJ1EDist_comm x.val y.val
  edist_triangle x y z := stableLevyJ1EDist_triangle x.val y.val z.val
  eq_of_edist_eq_zero := by
    intro x y h
    exact StableLevyJ1Path.ext (stableLevyJ1EDist_eq_zero_rightContinuous x.val y.val
      x.cadlag.isRightContinuous y.cadlag.isRightContinuous h)

theorem stableLevyJ1Path_edist_def (x y : StableLevyJ1Path) :
    edist x y = stableLevyJ1EDist x.val y.val := rfl

end ProSto.Basics
