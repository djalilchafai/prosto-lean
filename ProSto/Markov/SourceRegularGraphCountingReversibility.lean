import ProSto.Markov.SourceReversibleMeasureTheorem
import ProSto.Markov.SourceGraphNeighborWalk
import ProSto.Markov.SourceLatticeWalkTransition
import Mathlib.Topology.Instances.ZMod
import ProSto.Basics.UniformPMF

/-! Counting reversibility for regular undirected graph walks and their
integer-lattice and discrete-torus examples. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem count_reversible_equal_edge_weights {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty E] (K : E → E → ℝ≥0∞) :
    SourceReversibleMeasure K Measure.count ↔
      ∀ x y, 0<K x y → 0<K y x ∧ K x y=K y x := by
  rw [(count_measure_invariant_reversible_criteria K).2]
  constructor
  · intro eq x y h
    exact ⟨eq x y ▸ h,eq x y⟩
  · intro edges x y
    by_cases h : 0<K x y
    · exact (edges x y h).2
    by_cases h' : 0<K y x
    · exact (edges y x h').2.symm
    · simp only [not_lt,nonpos_iff_eq_zero] at h h'
      rw [h,h']

theorem regular_graph_count_reversible {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty E] (G : SimpleGraph E) [∀ x, Fintype (G.neighborSet x)]
    [DecidableRel G.Adj] (nonisolated : ∀ x, ¬G.IsIsolated x) (degree : ℕ)
    (regular : ∀ x, G.degree x=degree) :
    SourceReversibleMeasure (fun x y => graphNeighborWalkRow G nonisolated x y) Measure.count := by
  apply (count_measure_invariant_reversible_criteria _).2.mpr
  intro x y
  rw [graphNeighborWalkRow_entry,graphNeighborWalkRow_entry,regular x,regular y]
  simp only [G.adj_comm y x]

theorem integer_lattice_count_reversible (d : ℕ) (positive : 0<d) :
    SourceReversibleMeasure (fun x y => latticeWalkStepKernel d positive x {y}) Measure.count := by
  apply (count_measure_invariant_reversible_criteria _).2.mpr
  intro x y
  have sym (i : Fin d) : (x i-y i).natAbs=(y i-x i).natAbs := by rw [←neg_sub (y i),Int.natAbs_neg]
  simp only [latticeWalkStepKernel_atom,sym]

/-- The set of distinct nearest-neighbor steps modulo d. The two signs
coincide modulo 2 and therefore count as one neighbor in each direction. -/
def torusNeighborSteps (r d : ℕ) [NeZero d] : Finset (Fin r → ZMod d) :=
  (latticeStepDirections r).image (fun v i => (v i : ZMod d))

theorem torus_simple_walk_count_reversible (r d : ℕ) [NeZero d] (positive : 0<r) :
    let D := torusNeighborSteps r d
    ∃ K : (Fin r → ZMod d) → (Fin r → ZMod d) → ℝ≥0∞,
      (∀ x,∑' y,K x y=1) ∧ (∀ x y,K x y = if y-x∈D then (D.card : ℝ≥0∞)⁻¹ else 0) ∧
      SourceReversibleMeasure K Measure.count := by
  intro D
  have nonempty : D.Nonempty := (Finset.card_pos.mp (show 0<(latticeStepDirections r).card by
    rw [latticeStepDirections_card];omega)).image _
  have negmem (v : Fin r → ZMod d) (hv : v∈D) : -v∈D := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨-w,?_,?_⟩
    · simpa [mem_latticeStepDirections_iff] using hw
    · funext i; simp
  let p := uniformPMF D nonempty
  let K := fun x y : Fin r → ZMod d => p (y-x)
  have entries (x y) : K x y = if y-x∈D then (D.card : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : y-x∈D <;> simp [K,p,uniformPMF_apply,h]
  refine ⟨K,fun x => ?_,entries,(count_measure_invariant_reversible_criteria _).2.mpr ?_⟩
  · have h := (Equiv.addRight (-x)).tsum_eq (fun t => p t)
    simpa [K,sub_eq_add_neg] using h.trans p.tsum_coe
  · intro x y
    have both : y-x∈D ↔ x-y∈D :=
      ⟨fun h => by simpa only [neg_sub] using negmem _ h,
       fun h => by simpa only [neg_sub] using negmem _ h⟩
    simp only [entries,both]
end ProSto.Markov
