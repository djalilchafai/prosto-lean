import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.GroupTheory.Perm.Sign

/-! Right random walks on a countable semigroup from iid increments,
`ch-markov.tex` lines 455–459 and 467–468. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {G : Type*} [Semigroup G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- Multiply on the right in chronological order, starting from the sampled
initial state. No unit or inverse is needed. -/
def semigroupWalkPosition : ℕ → (G × (ℕ → G)) → G
  | 0, ω => ω.1
  | n + 1, ω => semigroupWalkPosition n ω * ω.2 n

/-- The law of the start and increments on the canonical product space. -/
def IsSemigroupIncrementWalk (ν U : Measure G) : Prop :=
  let P := ν.prod (Measure.infinitePi fun _ : ℕ => U)
  (∀ n, Measurable (semigroupWalkPosition (G := G) n)) ∧
  HasLaw (semigroupWalkPosition 0) ν P ∧
  (∀ (n : ℕ) (ω : G × (ℕ → G)), semigroupWalkPosition (n+1) ω = semigroupWalkPosition n ω * ω.2 n) ∧
  IndepFun (semigroupWalkPosition 0) Prod.snd P ∧
  iIndepFun (fun (n : ℕ) ω => ω.2 n) P ∧ ∀ n : ℕ, HasLaw (fun ω => ω.2 n) U P

/-- The construction allows every probability law on the increments. -/
theorem semigroupWalk_arbitrary_step_law (ν U : Measure G) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure U] : IsSemigroupIncrementWalk ν U := by
  let W := Measure.infinitePi (fun _ : ℕ => U)
  let P := ν.prod W
  have hs : HasLaw Prod.snd W P := measurePreserving_snd.hasLaw
  have hc (n : ℕ) : HasLaw (fun ω => ω.2 n) U P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).hasLaw.comp hs
  refine ⟨?_, measurePreserving_fst.hasLaw, fun _ _ => rfl, indepFun_prod measurable_id measurable_id,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hc measurable_snd.aemeasurable).mpr hs, hc⟩
  intro n
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hm : Measurable (fun p : G × G => p.1 * p.2) := measurable_of_countable _
    exact hm.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

private theorem isProbabilityMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    (s : Finset α) (hs : s.Nonempty) : IsProbabilityMeasure (Measure.uniformOfFinset s) := by
  constructor
  simp [Measure.uniformOfFinset]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- A nonempty finite step set gives the uniform law on that subset. -/
theorem semigroupWalk_uniform_steps [DecidableEq G] (ν : Measure G) [IsProbabilityMeasure ν]
    (s : Finset G) (hs : s.Nonempty) :
    let U := Measure.uniformOfFinset s
    IsSemigroupIncrementWalk ν U ∧
    ∀ g : G, U {g} = if g ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  have := isProbabilityMeasure_uniformOfFinset s hs
  refine ⟨semigroupWalk_arbitrary_step_law _ _, fun g => ?_⟩
  rw [Measure.uniformOfFinset_apply_singleton g]
  congr 1

/-- The finite symmetric group admits the walk with uniform transposition
increments, and those increments generate the full permutation group. -/
theorem symmetricGroup_walk_uniform_transpositions {α : Type*} [Fintype α] [DecidableEq α]
    [Nontrivial α] [MeasurableSpace (Equiv.Perm α)] [MeasurableSingletonClass (Equiv.Perm α)]
    (ν : Measure (Equiv.Perm α)) [IsProbabilityMeasure ν] :
    ∃ (s : Finset (Equiv.Perm α)) (hs : s.Nonempty),
      (∀ p, p ∈ s ↔ p.IsSwap) ∧ Subgroup.closure (s : Set (Equiv.Perm α)) = ⊤ ∧
      IsSemigroupIncrementWalk ν (Measure.uniformOfFinset s) := by
  classical
  let s := Finset.univ.filter (fun p : Equiv.Perm α => p.IsSwap)
  have hmem (p : Equiv.Perm α) : p ∈ s ↔ p.IsSwap := by simp [s]
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hs : s.Nonempty := ⟨Equiv.swap x y, (hmem _).2 ⟨x, y, hxy, rfl⟩⟩
  refine ⟨s, hs, hmem, ?_, (semigroupWalk_uniform_steps ν s hs).1⟩
  have he : (s : Set (Equiv.Perm α)) = {p | p.IsSwap} := Set.ext hmem
  rw [he, Equiv.Perm.closure_isSwap]

end ProSto.Markov
