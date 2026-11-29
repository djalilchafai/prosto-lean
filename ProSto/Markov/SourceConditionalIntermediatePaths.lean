import ProSto.Markov.SourceConditionalIteratedTransition

/-! The conditional probability of an endpoint as the sum over intermediate
path words on the given sample space, `ch-markov.tex` lines 316–321. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- For n+1 transitions, specifying the n intermediate observations partitions
the endpoint event. The same partition holds under conditioning at time zero. -/
theorem conditional_transition_eq_intermediate_path_sum
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Countable E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (n : ℕ) (x y : E) (hx : S.initialLaw x ≠ 0) :
    iteratedTransitionKernel S (n + 1) x {y} =
      S.measure[{ω | S.trajectory ω (n + 1) = y} | {ω | S.trajectory ω 0 = x}] ∧
    S.measure[{ω | S.trajectory ω (n + 1) = y} | {ω | S.trajectory ω 0 = x}] =
      ∑' a : Fin n → E, S.measure[{ω | S.trajectory ω (n + 1) = y ∧
        ∀ i : Fin n, S.trajectory ω (i.val + 1) = a i} | {ω | S.trajectory ω 0 = x}] := by
  refine ⟨(source_conditional_transition_singleton S (n + 1) x y hx).symm, ?_⟩
  let C (a : Fin n → E) := {ω | S.trajectory ω (n + 1) = y ∧
    ∀ i : Fin n, S.trajectory ω (i.val + 1) = a i}
  have hcover : {ω | S.trajectory ω (n + 1) = y} = ⋃ a, C a := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨fun i => S.trajectory ω (i.val + 1), h, fun _ => rfl⟩
    · intro h
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
      exact ha.1
  have hdisjoint : Pairwise (Function.onFun Disjoint C) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ω ha hb
    exact hab (funext fun i => (ha.2 i).symm.trans (hb.2 i))
  have hmeas (a : Fin n → E) : MeasurableSet (C a) := by
    have hatom (t : ℕ) (z : E) : MeasurableSet {ω | S.trajectory ω t = z} :=
      (measurableSet_singleton z).preimage (sourceMarkovProcess_coordinate_measurable S t)
    have hinterior : MeasurableSet {ω | ∀ i : Fin n, S.trajectory ω (i.val + 1) = a i} := by
      simpa only [Set.ofPred_forall] using
        MeasurableSet.iInter (fun i : Fin n => hatom (i.val + 1) (a i))
    exact (hatom (n + 1) y).inter hinterior
  rw [hcover, measure_iUnion hdisjoint hmeas]

end ProSto.Markov
