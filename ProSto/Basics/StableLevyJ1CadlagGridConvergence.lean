import ProSto.Basics.StableLevyJ1FiniteStepGridConvergence

/-! Genuine J1 convergence of the actual fixed-grid samplings of every
cadlag path. Regulation is derived by finite cuts and left nets; a
finite-step approximation and a metric triangle argument remove it. -/
open Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyJ1_dist_le_of_uniform_bound (x y : StableLevyJ1Path) (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ t,dist (x.val t) (y.val t) ≤ ε) : dist x y ≤ ε := by
  have hh := stableLevyJ1_edist_le_of_uniform_bound x y ε hb
  rw [edist_dist] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hh

theorem stableLevyJ1Path_grid_tendsto (x : StableLevyJ1Path) :
    Tendsto (fun n => stableLevyJ1GridStepPath n x.val) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by dsimp [η];positivity
  obtain ⟨K,h0,h1,happrox⟩ := stableLevyCadlag_finite_step_uniform_approximation x.val x.cadlag η hη
  let g := stableLevyFiniteStepPath K h0 x.val
  have hg : Tendsto (fun n => stableLevyJ1GridStepPath n g.val) atTop (𝓝 g) :=
    stableLevyJ1FiniteStep_grid_tendsto K h0 x.val
  have hclose : dist g x ≤ η := stableLevyJ1_dist_le_of_uniform_bound g x η hη.le (fun t => (happrox t).le)
  have hgrid (n : ℕ) : dist (stableLevyJ1GridStepPath n x.val) (stableLevyJ1GridStepPath n g.val) ≤ η := by
    apply stableLevyJ1_dist_le_of_uniform_bound _ _ η hη.le
    intro t
    change dist (x.val (stableLevyJ1GridFloor n t)) (g.val (stableLevyJ1GridFloor n t)) ≤ η
    rw [dist_comm]
    exact (happrox (stableLevyJ1GridFloor n t)).le
  filter_upwards [(Metric.tendsto_nhds.mp hg) η hη] with n hn
  have htri := dist_triangle (stableLevyJ1GridStepPath n x.val) (stableLevyJ1GridStepPath n g.val) x
  have htri2 := dist_triangle (stableLevyJ1GridStepPath n g.val) g x
  have hn1 := hgrid n
  dsimp only [η] at hη hclose hn hn1
  linarith

end ProSto.Basics
