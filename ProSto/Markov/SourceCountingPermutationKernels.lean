import ProSto.Markov.SourceReversibleMeasureTheorem
import ProSto.Markov.SourceModuloCyclePeriod
import ProSto.Markov.SourceKernelSemigroupPermutations
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Counting measure for permutation kernels, including their actual cycles. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]

theorem nonsymmetric_bistochastic_count_example (K : E → E → ℝ≥0∞)
    (rows : ∀ x,∑' y,K x y=1) (cols : ∀ y,∑' x,K x y=1)
    (asymm : ¬ ∀ x y,K x y=K y x) :
    (∀ x,∑' y,K x y=1) ∧ chapterInvariantMeasure K Measure.count ∧
    ¬SourceReversibleMeasure K Measure.count := by
  have c := count_measure_invariant_reversible_criteria K
  exact ⟨rows,c.1.mpr cols, fun h => asymm (c.2.mp h)⟩

def permutationWalk (σ : Equiv.Perm E) (x y : E) : ℝ≥0∞ := if y=σ x then 1 else 0

theorem permutation_walk_counts (σ : Equiv.Perm E) :
    (∀ x,∑' y,permutationWalk σ x y=1) ∧
    (∀ x y,permutationWalk σ x y=permutationWalk σ.symm y x) ∧
    chapterInvariantMeasure (permutationWalk σ) Measure.count ∧
    (SourceReversibleMeasure (permutationWalk σ) Measure.count ↔ σ=σ.symm) := by
  have row (s : Equiv.Perm E) (x : E) : ∑' y,permutationWalk s x y=1 := by
    simp [permutationWalk]
  have trans (x y : E) : permutationWalk σ x y=permutationWalk σ.symm y x := by
    simp only [permutationWalk,Equiv.eq_symm_apply,eq_comm]
  have c := count_measure_invariant_reversible_criteria (permutationWalk σ)
  refine ⟨row _,trans,c.1.mpr (fun y => by simpa only [trans _ y] using row σ.symm y),?_⟩
  rw [c.2]
  constructor
  · intro h
    ext x
    have e := h x (σ x)
    rw [trans (σ x) x] at e
    by_contra hn
    simp [permutationWalk,hn] at e
  · intro eq x y
    exact (trans x y).trans (congrArg (fun p : Equiv.Perm E => permutationWalk p y x) eq.symm)

theorem permutation_walk_reversible_iff_small_cycles (σ : Equiv.Perm E) :
    SourceReversibleMeasure (permutationWalk σ) Measure.count ↔
      ∀ x y, σ.SameCycle x y ↔ y=x ∨ y=σ x := by
  rw [(permutation_walk_counts σ).2.2.2]
  constructor
  · intro eq
    have inv (x : E) : σ (σ x)=x := (congrArg σ (DFunLike.congr_fun eq x)).trans (σ.apply_symm_apply x)
    have pow (n : ℕ) (x : E) : (σ^n) x=x ∨ (σ^n) x=σ x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        rcases ih with e|e <;> simp [e,inv]
    intro x y
    constructor
    · rintro ⟨k,rfl⟩
      cases k with
      | ofNat n => simpa using pow n x
      | negSucc n =>
        rw [zpow_negSucc,←inv_pow]
        change ((σ.symm)^(n+1)) x=x ∨ ((σ.symm)^(n+1)) x=σ x
        rw [←eq]
        exact pow (n+1) x
    · rintro (rfl|rfl)
      · exact Equiv.Perm.SameCycle.rfl
      · exact (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.rfl)
  · intro orbit
    ext x
    apply σ.injective
    rw [σ.apply_symm_apply]
    have cycle : σ.SameCycle x (σ (σ x)) :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl)
    rcases (orbit x _).mp cycle with e|e
    · exact e
    · exact e.trans (σ.injective e)

theorem forced_cycle_counting_not_reversible (d : ℕ) [NeZero d] (hd : 2<d) :
    (∀ x y : ZMod d, moduloCycleMatrix d x y=permutationWalk (Equiv.addRight 1) x y) ∧
    (∀ n (x : ZMod d), 0<countableKernelPower (moduloCycleMatrix d) n x x ↔ d∣n) ∧
    chapterInvariantMeasure (moduloCycleMatrix d) Measure.count ∧
    ¬SourceReversibleMeasure (moduloCycleMatrix d) Measure.count := by
  have eq : moduloCycleMatrix d=permutationWalk (Equiv.addRight (1 : ZMod d)) := rfl
  have power := (moduloCycle_entries_and_powers d).2.2
  refine ⟨fun _ _ => rfl,?_,eq ▸ (permutation_walk_counts (Equiv.addRight (1 : ZMod d))).2.2.1,?_⟩
  · intro n x
    rw [power]
    by_cases div : d ∣ n <;> simp [ZMod.natCast_eq_zero_iff,div]
  · intro h
    have symm := (count_measure_invariant_reversible_criteria (moduloCycleMatrix d)).2.mp h 0 1
    have nz : (2 : ZMod d)≠0 := by
      change ¬ ((2 : ℕ) : ZMod d)=0
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hd
    simp [moduloCycleMatrix,one_add_one_eq_two,Ne.symm nz] at symm

end ProSto.Markov
