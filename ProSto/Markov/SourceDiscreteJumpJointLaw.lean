import ProSto.Markov.SourceDiscreteJumpTimeRecursion
import ProSto.Markov.SourceStrongMarkovFiniteEndpoint
import ProSto.Poisson.CtmcActualDiscreteExitAtoms

/-! The joint holding-time and destination law on the original chain, Markov lines 1125–1131. -/

open MeasureTheory ProbabilityTheory ProSto.Poisson Set
open scoped ENNReal ProbabilityTheory
namespace ProSto.Markov

variable {E Ω : Type*}

/-- A holding duration m followed by a jump to y, recorded with finite witnesses
for the current and next epochs so no path is evaluated at infinity. -/
def discreteHoldingDestinationEvent (X : Ω → ℕ → E) (n m : ℕ) (y : E) : Set Ω :=
  {ω | ∃ u : ℕ, discretePathJumpTime (X ω) n = ↑u ∧
    discretePathJumpTime (X ω) (n+1) = ↑(u+m) ∧ X ω (u+m) = y}

/-- On the shifted path the state is x at each of the first m observations
and y at the next observation. -/
def discreteHoldingWordEvent (X : Ω → ℕ → E) (n m : ℕ) (x y : E) : Set Ω :=
  {ω | ∃ u : ℕ, discretePathJumpTime (X ω) n = ↑u ∧
    (∀ j < m, X ω (u+j) = x) ∧ X ω (u+m) = y}

private theorem next_jump_iff_shifted_exit (w : ℕ → E) (n u m : ℕ)
    (hu : discretePathJumpTime w n = ↑u) :
    discretePathJumpTime w (n+1) = ↑(u+m) ↔
      sourceCtmcFirstExitIndex (fun j => w (u+j)) = ↑m := by
  rw [show discretePathJumpTime w (n+1) = _ from sourceCtmcEmbeddedIndex_next w n u hu]
  cases hv : sourceCtmcFirstExitIndex (fun j => w (u+j)) with
  | top => simp only [WithTop.add_top, Nat.cast_withTop, WithTop.top_ne_coe]
  | coe v => change (↑(u+v) = (↑(u+m) : WithTop ℕ)) ↔ (↑v = (↑m : WithTop ℕ)); simp

private theorem holding_word_iff_exit_atom (z : ℕ → E) (x y : E) (hy : y ≠ x) (d : ℕ) :
    ((∀ j < d+1, z j = x) ∧ z (d+1) = y) ↔ z ∈ sourceCtmcFirstExitAtom x y d := by
  change _ ↔ z 0 = x ∧ sourceCtmcFirstExitIndex z = ↑(d+1) ∧ z (d+1) = y
  rw [sourceCtmcFirstExitIndex_eq_succ_iff]
  constructor
  · rintro ⟨hs, he⟩
    have h0 := hs 0 (by omega)
    exact ⟨h0, ⟨fun j hj => (hs j (by omega)).trans h0.symm, by simpa [h0, he] using hy⟩, he⟩
  · rintro ⟨h0, ⟨hs,_⟩,he⟩
    exact ⟨fun j hj => (hs j (by omega)).trans h0,he⟩

variable [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSingletonClass E] in
/-- On the finite endpoint fiber, the actual duration and destination event is precisely
the finite holding word, pathwise, even for endpoint fibers of zero probability. -/
theorem discrete_jump_joint_event_iff (S : SourceMarkovProcess Ω E) (n m : ℕ) (hm : 0 < m)
    (x y : E) (hxy : x ≠ y) (ω : Ω)
    (hω : ω ∈ finiteStoppingEndpoint S (fun η => discretePathJumpTime (S.trajectory η) n) x) :
    ω ∈ discreteHoldingDestinationEvent S.trajectory n m y ↔
      ω ∈ discreteHoldingWordEvent S.trajectory n m x y := by
  obtain ⟨u, hu, hx⟩ := hω
  cases m with
  | zero => omega
  | succ d =>
    have atom := holding_word_iff_exit_atom (fun j => S.trajectory ω (u+j)) x y hxy.symm d
    constructor
    · rintro ⟨v, hv, hn, hy⟩
      have he : v = u := WithTop.coe_injective (hv.symm.trans hu)
      subst v
      exact ⟨u, hu, atom.mpr ⟨by simpa using hx,
        (next_jump_iff_shifted_exit _ n u _ hu).mp hn, hy⟩⟩
    · rintro ⟨v, hv, hs, hy⟩
      have he : v = u := WithTop.coe_injective (hv.symm.trans hu)
      subst v
      have ha := atom.mp ⟨hs,hy⟩
      exact ⟨u, hu, (next_jump_iff_shifted_exit _ n u _ hu).mpr ha.2.1, hy⟩

/-- Strong Markov at the actual nth epoch gives both equalities in the displayed formula.
The conditional probabilities are taken on the original sample space. -/
theorem discrete_jump_joint_conditional_law (S : SourceMarkovProcess Ω E) (n m : ℕ)
    (hm : 0 < m) (x y : E) (hxy : x ≠ y)
    (hp : S.measure (finiteStoppingEndpoint S (fun ω => discretePathJumpTime (S.trajectory ω) n) x) ≠ 0) :
    let H := finiteStoppingEndpoint S (fun ω => discretePathJumpTime (S.trajectory ω) n) x
    S.measure[discreteHoldingDestinationEvent S.trajectory n m y | H] =
      S.measure[discreteHoldingWordEvent S.trajectory n m x y | H] ∧
    S.measure[discreteHoldingWordEvent S.trajectory n m x y | H] =
      S.transition x x ^ (m-1) * S.transition x y := by
  let T := fun ω => discretePathJumpTime (S.trajectory ω) n
  let H := finiteStoppingEndpoint S T x
  have ht := discrete_jump_times_stopping S n
  have hH : MeasurableSet H := by
    have eq : H = ⋃ t : ℕ, {ω | T ω = ↑t ∧ S.trajectory ω t = x} := by
      ext ω
      simp [H, finiteStoppingEndpoint]
    rw [eq]
    exact MeasurableSet.iUnion fun t => (measurableSet_generalPathStoppingFiber _ _ T ht t).inter
      (sourceMarkovProcess_coordinate_measurable S t (measurableSet_singleton _))
  refine ⟨measure_congr (ae_cond_of_forall_mem hH (fun ω hω => propext (discrete_jump_joint_event_iff S n m hm x y hxy ω hω))), ?_⟩
  cases m with
  | zero => omega
  | succ d =>
    let C := sourceCtmcFirstExitAtom x y d
    have hword : discreteHoldingWordEvent S.trajectory n (d+1) x y =
        {ω | ∃ t : ℕ, T ω = ↑t ∧ (fun j => S.trajectory ω (t+j)) ∈ C} := by
      ext ω
      exact exists_congr fun u => and_congr_right fun _ =>
        holding_word_iff_exit_atom (fun j => S.trajectory ω (u+j)) x y hxy.symm d
    have hf := strongMarkov_finiteEndpoint_event S T ht x hp univ MeasurableSet.univ C
      (sourceCtmcFirstExitAtom_measurable x y hxy.symm d)
    let := S.probability
    let : IsProbabilityMeasure S.measure[|finiteStoppingEndpoint S T x] := cond_isProbabilityMeasure hp
    rw [hword]
    have hmass := sourceCtmcFirstExitAtom_measure (canonicalSourceLawFrom S.transition S.transition_row_sum x) x y hxy.symm d
    rw [canonicalSourceLawFrom_initial_self, one_mul] at hmass
    change (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure C =
      S.transition x x ^ d * S.transition x y at hmass
    rw [Set.inter_univ, measure_univ, mul_one] at hf
    exact hf.trans hmass

end ProSto.Markov
