import ProSto.Markov.SourceKakutaniDirichletClauses
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! Archived observations after the Kakutani theorem (lines 1418, 1420–1421):
boundary maximum principle and adaptation to walks on a graph or its edges. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Every harmonic solution lies between any lower and upper bounds of
its boundary data. This includes the minimum and maximum on the finite boundary. -/
theorem archived_dirichlet_maximum_principle (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w,K z w = 1)
    (D : Set E) (hD : D.Finite) (hB : (sourceOuterBoundary K D).Finite)
    (hExit : ∀ x ∈ D ∪ sourceOuterBoundary K D, homogeneousMarkovPathMeasure K hK x
      {ω | sourcePathFirstHit (sourceOuterBoundary K D) ω < ⊤} = 1)
    (g : sourceOuterBoundary K D → ℝ) (u : ↥(D ∪ sourceOuterBoundary K D) → ℝ)
    (hu : sourceDirichletSolution K D g u) (a b : ℝ) (hg : ∀ y, a ≤ g y ∧ g y ≤ b)
    (x : ↥(D ∪ sourceOuterBoundary K D)) : a ≤ u x ∧ u x ≤ b := by
  let B := sourceOuterBoundary K D
  have hfin z hz := (dirichlet_exit_probability_one_iff (homogeneousMarkovPathMeasure K hK z) B).mp (hExit z hz)
  rw [sourceDirichletSolution_eq_kakutani K hK D hD hB hfin g u hu x]
  let μ := homogeneousMarkovPathMeasure K hK x
  have hint := sourceKakutaniFunction_integrable K hK B hB g x
  have hb : ∀ᵐ ω ∂μ, a ≤ sourceDirichletExitPayoff B g ω ∧ sourceDirichletExitPayoff B g ω ≤ b := by
    filter_upwards [hfin x x.prop] with ω hw
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp hw
    rw [sourceDirichletExitPayoff_of_firstHit B g ω n hn.symm]
    exact hg _
  constructor
  · simpa [sourceKakutaniFunction,μ,B] using integral_mono_ae (integrable_const a) hint (hb.mono fun _ h => h.1)
  · simpa [sourceKakutaniFunction,μ,B] using integral_mono_ae hint (integrable_const b) (hb.mono fun _ h => h.2)

/-- A walk with positive probabilities exactly on the graph edges has the
graph's ordinary outer vertex boundary. Its first boundary entrance gives
the unique Dirichlet solution. -/
theorem archived_graph_walk_kakutani (G : SimpleGraph E) (P : E → PMF E)
    (hadj : ∀ x y, 0 < P x y ↔ G.Adj x y) (D : Set E) (hD : D.Finite) (hnD : D.Nonempty)
    (hB : (sourceOuterBoundary (fun x y => P x y) D).Finite)
    (hnB : (sourceOuterBoundary (fun x y => P x y) D).Nonempty)
    (hExit : ∀ x ∈ D ∪ sourceOuterBoundary (fun x y => P x y) D,
      homogeneousMarkovPathMeasure (fun x y => P x y) (fun z => (P z).tsum_coe) x
        {ω | sourcePathFirstHit (sourceOuterBoundary (fun x y => P x y) D) ω < ⊤} = 1)
    (g : sourceOuterBoundary (fun x y => P x y) D → ℝ) :
    let K := fun x y => P x y
    let B := sourceOuterBoundary K D
    B = {y | y ∉ D ∧ ∃ z ∈ D, G.Adj z y} ∧
      ∃ u : ↥(D ∪ B) → ℝ, sourceDirichletSolution K D g u ∧
        (∀ x, u x = ∫ ω, sourceDirichletExitPayoff B g ω ∂homogeneousMarkovPathMeasure K
          (fun z => (P z).tsum_coe) x) ∧ ∀ v, sourceDirichletSolution K D g v → v = u := by
  let K := fun x y => P x y
  let B := sourceOuterBoundary K D
  have hK (z : E) := (P z).tsum_coe
  have hf z hz := (dirichlet_exit_probability_one_iff (homogeneousMarkovPathMeasure K hK z) B).mp (hExit z hz)
  obtain ⟨hsol,hu⟩ := dirich_full_source_theorem K hK D hD hnD hB hnB hf g
  refine ⟨?_,_,hsol,fun _ => rfl,hu⟩
  ext y
  simp only [sourceOuterBoundary,mem_ofPred_eq]
  exact and_congr_right fun _ => exists_congr fun z => and_congr_right fun _ => hadj z y

/-- For a walk whose states themselves are edges, the corresponding boundary
consists of the exterior edges that share a vertex with an interior edge. -/
theorem archived_edge_walk_outer_boundary {V : Type*} (G : SimpleGraph V)
    (P : G.edgeSet → PMF G.edgeSet) (h : ∀ e e', 0 < P e e' ↔ G.lineGraph.Adj e e')
    (D : Set G.edgeSet) :
    sourceOuterBoundary (fun e e' => P e e') D =
      {e' | e' ∉ D ∧ ∃ e ∈ D, e ≠ e' ∧ ∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)} := by
  ext e'
  exact and_congr_right fun _ => exists_congr fun e => and_congr_right fun _ =>
    (h e e').trans G.lineGraph_adj_iff_exists

end ProSto.Markov
