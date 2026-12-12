import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.SourceIrreducibleClassPartition

/-! The bookkeeping of incoming edges of an invariant measure and the
singleton class of a state without an incoming edge, French lines 1649–1656. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem invariant_incoming_edge_balance (K : E → E → ℝ≥0∞) (μ : Measure E)
    (hi : chapterInvariantMeasure K μ) (y : E) :
    (∑' x : {x // 0 < K x y}, μ {x.val} * K x y) = μ {y} := by
  classical
  have hm : Function.support (fun x => μ {x} * K x y) ⊆ {x | 0 < K x y} := by
    intro x hx
    change 0 < K x y
    exact pos_iff_ne_zero.mpr fun h => hx (by simp [h])
  calc
    _ = ∑' x, μ {x} * K x y := tsum_subtype_eq_of_support_subset hm
    _ = _ := by simpa only [mul_comm] using hi.2.2 y

theorem state_without_incoming_edges (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y = 1)
    (y : E) (h : ∀ x, ¬ 0 < K x y) :
    (∀ μ : Measure E, chapterInvariantMeasure K μ → μ {y} = 0) ∧
      (∀ n x, countableKernelPower K (n+1) x y = 0) ∧
      sourceCommunicationClass K y = {y} ∧ sourceIsTransientClass K hr {y} := by
  have hz (x : E) : K x y = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt (h x))
  have hp (n : ℕ) (x : E) : countableKernelPower K (n+1) x y = 0 := by
    simp [countableKernelPower,countableKernelComp,hz]
  have noleads (x : E) : ¬ sourceKernelLeads K x y := by
    rintro ⟨k,hk,hpos⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simpa [hp] using hpos
  have hclass : sourceCommunicationClass K y = {y} := by
    ext x
    constructor
    · rintro (he | ⟨_,hxy⟩)
      · exact he.symm
      · exact (noleads x hxy).elim
    · intro h
      exact Or.inl (show x=y from h).symm
  have hgreen : kernelGreenPotential K y y = 1 := by
    change (∑' n, countableKernelPower K n y y) = 1
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [hp,tsum_zero,add_zero]
    simp [countableKernelPower]
  refine ⟨fun μ hi => ?_,hp,hclass,⟨⟨y,hclass⟩,?_⟩⟩
  · simpa [hz] using (hi.2.2 y).symm
  · intro x hx
    have hxy : x = y := hx
    rw [hxy,sourceStateTransient_iff_green,hgreen]; simp

end ProSto.Markov
