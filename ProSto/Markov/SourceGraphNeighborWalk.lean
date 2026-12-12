import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Combinatorics.SimpleGraph.Finite
import ProSto.Basics.UniformPMF

/-! The random walk with a uniform transition law on graph neighbors,
`ch-markov.tex` lines 460–463. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

variable {V : Type*} (G : SimpleGraph V) [∀ x, Fintype (G.neighborSet x)]

/-- The uniform row at a vertex of positive finite degree. -/
noncomputable def graphNeighborWalkRow (h : ∀ x, ¬ G.IsIsolated x) (x : V) : PMF V :=
  uniformPMF (G.neighborFinset x) ((G.neighborFinset_nonempty x).mpr (h x))

theorem graphNeighborWalkRow_entry [DecidableRel G.Adj] (h : ∀ x, ¬ G.IsIsolated x) (x y : V) :
    graphNeighborWalkRow G h x y = if G.Adj x y then (G.degree x : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold graphNeighborWalkRow
  rw [uniformPMF_apply]
  by_cases ha : G.Adj x y <;> simp [G.mem_neighborFinset, ha]

/-- Construct a primitive homogeneous Markov chain for every initial law.
Every transition row is the uniform law on precisely the adjacent vertices. -/
theorem graph_uniform_neighbor_chain [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    [DecidableEq V] [DecidableRel G.Adj] (h : ∀ x, ¬ G.IsIsolated x)
    (ν : Measure V) [IsProbabilityMeasure ν] :
    ∃ S : SourceMarkovProcess (ℕ → V) V,
      S.initialLaw = (fun x => ν {x}) ∧ S.trajectory = id ∧
      (∀ x, S.transition x = graphNeighborWalkRow G h x) ∧
      ∀ x y, S.transition x y = if G.Adj x y then (G.degree x : ℝ≥0∞)⁻¹ else 0 := by
  let K (x y : V) := graphNeighborWalkRow G h x y
  have hK (x : V) : ∑' y, K x y = 1 := (graphNeighborWalkRow G h x).tsum_coe
  let S := sourceMarkovProcess_from_initial_kernel (fun x => ν {x})
    (probabilityMeasure_atom_sum ν inferInstance) K hK
  exact ⟨S, rfl, rfl, fun _ => rfl, graphNeighborWalkRow_entry G h⟩

end ProSto.Markov
