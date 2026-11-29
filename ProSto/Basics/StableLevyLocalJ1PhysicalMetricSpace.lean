import ProSto.Basics.StableLevyLocalJ1PhysicalIntegralEquivalence

/-! The physical-time integral local J1 metric on actual cadlag paths,
with its topology identified by a proved homeomorphism to the normalized
integral construction. -/
open MeasureTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

structure StableLevyPhysicalLocalJ1Path where
  path : StableLevyLocalJ1Path

@[ext] theorem StableLevyPhysicalLocalJ1Path.ext {x y : StableLevyPhysicalLocalJ1Path}
    (h : x.path = y.path) : x = y := by cases x;cases y;cases h;rfl

instance : Inhabited StableLevyPhysicalLocalJ1Path := ⟨⟨default⟩⟩

theorem stableLevyLocalJ1PhysicalDistance_self (x : StableLevyLocalJ1Path) :
    stableLevyLocalJ1PhysicalDistance x x = 0 := by
  simp [stableLevyLocalJ1PhysicalDistance,stableLevyLocalJ1PhysicalIntegrand,stableLevyLocalJ1PhysicalHorizonDistance]

theorem stableLevyLocalJ1PhysicalDistance_comm (x y : StableLevyLocalJ1Path) :
    stableLevyLocalJ1PhysicalDistance x y = stableLevyLocalJ1PhysicalDistance y x := by
  unfold stableLevyLocalJ1PhysicalDistance stableLevyLocalJ1PhysicalIntegrand stableLevyLocalJ1PhysicalHorizonDistance
  simp only [dist_comm]

theorem stableLevyLocalJ1PhysicalDistance_triangle (x y z : StableLevyLocalJ1Path) :
    stableLevyLocalJ1PhysicalDistance x z ≤ stableLevyLocalJ1PhysicalDistance x y+stableLevyLocalJ1PhysicalDistance y z := by
  rw [stableLevyLocalJ1PhysicalDistance,stableLevyLocalJ1PhysicalDistance,stableLevyLocalJ1PhysicalDistance,
    ← integral_add (stableLevyLocalJ1PhysicalIntegrand_integrable x y) (stableLevyLocalJ1PhysicalIntegrand_integrable y z)]
  apply integral_mono (stableLevyLocalJ1PhysicalIntegrand_integrable x z)
    ((stableLevyLocalJ1PhysicalIntegrand_integrable x y).add (stableLevyLocalJ1PhysicalIntegrand_integrable y z))
  intro H
  have ht : stableLevyLocalJ1PhysicalHorizonDistance x z H ≤
      stableLevyLocalJ1PhysicalHorizonDistance x y H+stableLevyLocalJ1PhysicalHorizonDistance y z H := by
    unfold stableLevyLocalJ1PhysicalHorizonDistance
    exact (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) H.property).trans_eq (mul_add _ _ _)
  change min 1 (stableLevyLocalJ1PhysicalHorizonDistance x z H) ≤
    min 1 (stableLevyLocalJ1PhysicalHorizonDistance x y H)+min 1 (stableLevyLocalJ1PhysicalHorizonDistance y z H)
  by_cases hxy : 1 ≤ stableLevyLocalJ1PhysicalHorizonDistance x y H
  · rw [min_eq_left hxy]
    have hn := le_min (by norm_num : (0 : ℝ) ≤ 1) (stableLevyLocalJ1PhysicalHorizonDistance_nonneg y z H)
    exact (min_le_left _ _).trans (by linarith)
  · by_cases hyz : 1 ≤ stableLevyLocalJ1PhysicalHorizonDistance y z H
    · rw [min_eq_left hyz]
      have hn := le_min (by norm_num : (0 : ℝ) ≤ 1) (stableLevyLocalJ1PhysicalHorizonDistance_nonneg x y H)
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge hxy),min_eq_right (le_of_not_ge hyz)]
      exact (min_le_right _ _).trans ht

instance stableLevyPhysicalLocalJ1Path_metricSpace : MetricSpace StableLevyPhysicalLocalJ1Path where
  dist x y := stableLevyLocalJ1PhysicalDistance x.path y.path
  dist_self x := stableLevyLocalJ1PhysicalDistance_self x.path
  dist_comm x y := stableLevyLocalJ1PhysicalDistance_comm x.path y.path
  dist_triangle x y z := stableLevyLocalJ1PhysicalDistance_triangle x.path y.path z.path
  eq_of_dist_eq_zero := by
    intro x y h
    apply StableLevyPhysicalLocalJ1Path.ext
    have hh := (stableLevyLocalJ1PhysicalDistance_tendsto_iff (fun _ => x.path) y.path).mp
      (show Tendsto (fun _ : ℕ => stableLevyLocalJ1PhysicalDistance x.path y.path) atTop (𝓝 0) from
        h ▸ tendsto_const_nhds)
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hh)

instance : MeasurableSpace StableLevyPhysicalLocalJ1Path := borel _
instance : BorelSpace StableLevyPhysicalLocalJ1Path := ⟨rfl⟩

def stableLevyLocalJ1PhysicalEquiv : StableLevyLocalJ1Path ≃ StableLevyPhysicalLocalJ1Path where
  toFun x := ⟨x⟩
  invFun x := x.path
  left_inv _ := rfl
  right_inv _ := rfl

theorem stableLevyLocalJ1PhysicalEquiv_continuous : Continuous stableLevyLocalJ1PhysicalEquiv := by
  apply continuous_iff_seqContinuous.mpr
  intro x y hx
  apply Metric.tendsto_nhds.mpr
  have hn : Tendsto (fun n => dist (x n) y) atTop (𝓝 0) := by
    simpa only [dist_self] using hx.dist (tendsto_const_nhds (x := y))
  have hp := (stableLevyLocalJ1PhysicalDistance_tendsto_iff x y).mpr hn
  intro ε hε
  exact (tendsto_order.mp hp).2 ε hε

theorem stableLevyLocalJ1PhysicalEquiv_symm_continuous : Continuous stableLevyLocalJ1PhysicalEquiv.symm := by
  change Continuous (fun x : StableLevyPhysicalLocalJ1Path => x.path)
  apply continuous_iff_seqContinuous.mpr
  intro x y hx
  have hp : Tendsto (fun n => stableLevyLocalJ1PhysicalDistance (x n).path y.path) atTop (𝓝 0) := by
    change Tendsto (fun n => dist (x n) y) atTop (𝓝 0)
    simpa only [dist_self] using hx.dist (tendsto_const_nhds (x := y))
  have hn := (stableLevyLocalJ1PhysicalDistance_tendsto_iff (fun n => (x n).path) y.path).mp hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (tendsto_order.mp hn).2 ε hε

def stableLevyLocalJ1PhysicalHomeomorph : StableLevyLocalJ1Path ≃ₜ StableLevyPhysicalLocalJ1Path where
  toEquiv := stableLevyLocalJ1PhysicalEquiv
  continuous_toFun := stableLevyLocalJ1PhysicalEquiv_continuous
  continuous_invFun := stableLevyLocalJ1PhysicalEquiv_symm_continuous

instance : TopologicalSpace.SeparableSpace StableLevyPhysicalLocalJ1Path :=
  stableLevyLocalJ1PhysicalHomeomorph.surjective.denseRange.separableSpace
    stableLevyLocalJ1PhysicalHomeomorph.continuous

end ProSto.Basics
