import ProSto.Markov.SourceWeakMarkovComplete
import Mathlib.Probability.ConditionalProbability

/-! The reverse-ordered past and future blocks in the weak Markov display,
`ch-markov.tex` lines 561–563 and 569–582. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov

/-- In the printed order this is (wₘ₊ₙ,…,wₘ), including the pivot wₘ. -/
def reverseMarkovBlock {E : Type*} (m n : ℕ) (w : ℕ → E) (i : Fin (n+1)) : E :=
  w (m+i.rev.val)

variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private abbrev blockEvent (S : SourceMarkovProcess Ω E) (m n : ℕ) (C : Set (Fin (n+1) → E)) :=
  {ω | reverseMarkovBlock m n (S.trajectory ω) ∈ C}

omit [Countable E] in
private lemma pivotMeasurable (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E) :
    MeasurableSet {ω | S.trajectory ω m = x} :=
  sourceMarkovProcess_coordinate_measurable S m (measurableSet_singleton _)

omit [Countable E] [MeasurableSingletonClass E] in
private lemma blockMeasurable (m n : ℕ) : Measurable (reverseMarkovBlock (E := E) m n) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (m+i.rev.val)

private lemma pastBlockMeasurable (S : SourceMarkovProcess Ω E) (m : ℕ) (A : Set (Fin (m+1) → E)) :
    MeasurableSet[sourceMarkovProcessFiltration S m] (blockEvent S 0 m A) := by
  have hh : Measurable[sourceMarkovProcessFiltration S m] (generalPathPrefix S.trajectory m) := comap_measurable _
  have hrev : Measurable (fun a (i : Fin (m+1)) => (a : Fin (m+1) → E) i.rev) := measurable_of_countable _
  have he : blockEvent S 0 m A = ((fun a (i : Fin (m+1)) => (a : Fin (m+1) → E) i.rev) ∘
      generalPathPrefix S.trajectory m) ⁻¹' A := by
    ext ω
    change (fun i : Fin (m+1) => S.trajectory ω (0+i.rev.val)) ∈ A ↔
      (fun i : Fin (m+1) => S.trajectory ω i.rev.val) ∈ A
    simp
  exact he ▸ (hrev.comp hh) (Set.to_countable A).measurableSet

omit [Countable E] [MeasurableSingletonClass E] in
private lemma shiftBlockEvent (S : SourceMarkovProcess Ω E) (m n : ℕ) (C : Set (Fin (n+1) → E)) :
    blockEvent S m n C = (sourceMarkovTimeShift S m) ⁻¹' ((reverseMarkovBlock 0 n) ⁻¹' C) := by
  ext ω
  change (fun i : Fin (n+1) => S.trajectory ω (m+i.rev.val)) ∈ C ↔
    (fun i : Fin (n+1) => S.trajectory ω (m+(0+i.rev.val))) ∈ C
  simp

/-- Given a positive-mass pivot, both the entire shifted chain and its
independence from the full past hold for the ordinary event-conditioned measure. -/
theorem weakMarkov_shift_given_pivot (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0) :
    let Q := S.measure[|{ω | S.trajectory ω m = x}]
    (∃ R : SourceMarkovProcess Ω E, R.measure = Q ∧
      R.trajectory = (fun ω j => S.trajectory ω (m+j)) ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    Indep (MeasurableSpace.comap (fun ω j => S.trajectory ω (m+j)) MeasurableSpace.pi)
      (sourceMarkovProcessFiltration S m) Q := by
  have h := sourceMarkov_weakMarkov S m x hx
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- Homogeneity identifies the conditional law of the reversed future
block with that of the canonical chain started at x. This is defined for
every x, irrespective of its mass under the initial distribution. -/
theorem weakMarkov_reverse_future_law (S : SourceMarkovProcess Ω E) (m n : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0) (C : Set (Fin (n+1) → E)) :
    S.measure[{ω | reverseMarkovBlock m n (S.trajectory ω) ∈ C} | {ω | S.trajectory ω m = x}] =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ((reverseMarkovBlock 0 n) ⁻¹' C) := by
  let h := (sourceMarkov_weakMarkov S m x hx).2.2.1
  have hm : Measurable (sourceMarkovTimeShift S m) :=
    measurable_pi_iff.mpr fun j => sourceMarkovProcess_coordinate_measurable S (m+j)
  let A := (reverseMarkovBlock 0 n) ⁻¹' C
  have ha : MeasurableSet A := blockMeasurable 0 n (Set.to_countable C).measurableSet
  have hh := congrArg (fun ν : Measure (ℕ → E) => ν A) h
  rw [Measure.map_apply hm ha] at hh
  change sourceMarkovStateConditionedMeasure S m x (blockEvent S m n C) = _
  rw [shiftBlockEvent]
  exact hh

/-- Conditional independence gives the starred step of the display for
arbitrary subsets of both finite state-word spaces. -/
theorem weakMarkov_reverse_blocks_independent (S : SourceMarkovProcess Ω E) (m n : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0) (A : Set (Fin (m+1) → E)) (C : Set (Fin (n+1) → E)) :
    let H := {ω | S.trajectory ω m = x}
    let F := {ω | reverseMarkovBlock m n (S.trajectory ω) ∈ C}
    let D := {ω | reverseMarkovBlock 0 m (S.trajectory ω) ∈ A}
    S.measure[F ∩ D | H] = S.measure[F | H] * S.measure[D | H] := by
  let C' := (reverseMarkovBlock 0 n) ⁻¹' C
  let F := blockEvent S m n C
  have hm : MeasurableSet[MeasurableSpace.comap (sourceMarkovTimeShift S m) MeasurableSpace.pi] F := by
    have hC : MeasurableSet C' := blockMeasurable 0 n (Set.to_countable C).measurableSet
    change MeasurableSet[MeasurableSpace.comap (sourceMarkovTimeShift S m) MeasurableSpace.pi] (blockEvent S m n C)
    rw [shiftBlockEvent]
    exact (comap_measurable (sourceMarkovTimeShift S m)) hC
  exact ((weakMarkov_shift_given_pivot S m x hx).2.indepSet_of_measurableSet
    hm (pastBlockMeasurable S m A)).measure_inter_eq_mul

/-- Every equality in the source display, in the printed order. The last
line uses the original process conditioned at time zero and therefore
requires x to have positive initial mass as well as positive mass at time m. -/
theorem weakMarkov_reverse_block_display (S : SourceMarkovProcess Ω E) (m n : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0)
    (h0 : S.measure {ω | S.trajectory ω 0 = x} ≠ 0) (A : Set (Fin (m+1) → E)) (C : Set (Fin (n+1) → E)) :
    let P := S.measure
    let H := {ω | S.trajectory ω m = x}
    let H₀ := {ω | S.trajectory ω 0 = x}
    let D := {ω | reverseMarkovBlock 0 m (S.trajectory ω) ∈ A}
    let F := {ω | reverseMarkovBlock m n (S.trajectory ω) ∈ C}
    let F₀ := {ω | reverseMarkovBlock 0 n (S.trajectory ω) ∈ C}
    P[F ∩ D | H] = P ((F ∩ D) ∩ H) / P H ∧
    P ((F ∩ D) ∩ H) / P H = P[F | H] * P (D ∩ H) / P H ∧
    P[F | H] * P (D ∩ H) / P H = P[F | H] * P[D | H] ∧
    P[F | H] * P[D | H] = P[F₀ | H₀] * P[D | H] := by
  let P := S.measure
  let H := {ω | S.trajectory ω m = x}
  let D := blockEvent S 0 m A
  let F := blockEvent S m n C
  have ratio (B : Set Ω) : P[B | H] = P (B ∩ H)/P H := by
    rw [cond_apply (pivotMeasurable S m x), Set.inter_comm, div_eq_mul_inv, mul_comm]
  have hind : P[F ∩ D | H] = P[F | H] * P[D | H] := weakMarkov_reverse_blocks_independent S m n x hx A C
  have hstep : P[F | H] * P (D ∩ H) / P H = P[F | H] * P[D | H] := by
    rw [ratio D, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  exact ⟨ratio _, (ratio _).symm.trans (hind.trans hstep.symm), hstep, congrArg (· * P[D | H])
    ((weakMarkov_reverse_future_law S m n x hx C).trans (weakMarkov_reverse_future_law S 0 n x h0 C).symm)⟩

/-- The archived display at lines 564–568 gives three whole finite-word laws:
conditioning on a specified past history, conditioning on its last state,
and restarting at that state at time zero. -/
theorem weakMarkov_reverse_history_laws (S : SourceMarkovProcess Ω E) (m n : ℕ)
    (a : Fin (m+1) → E)
    (hd : S.measure {ω | reverseMarkovBlock 0 m (S.trajectory ω) = a} ≠ 0)
    (h0 : S.measure {ω | S.trajectory ω 0 = a 0} ≠ 0) :
    let D := {ω | reverseMarkovBlock 0 m (S.trajectory ω) = a}
    let H := {ω | S.trajectory ω m = a 0}
    let H₀ := {ω | S.trajectory ω 0 = a 0}
    let F := fun ω => reverseMarkovBlock m n (S.trajectory ω)
    let F₀ := fun ω => reverseMarkovBlock 0 n (S.trajectory ω)
    (S.measure[|D]).map F = (S.measure[|H]).map F ∧
      (S.measure[|H]).map F = (S.measure[|H₀]).map F₀ := by
  let := S.probability
  let P := S.measure
  let D := {ω | reverseMarkovBlock 0 m (S.trajectory ω) = a}
  let H := {ω | S.trajectory ω m = a 0}
  let F := fun ω => reverseMarkovBlock m n (S.trajectory ω)
  have hsub : D ⊆ H := by
    intro ω hω
    have he := congrFun hω (0 : Fin (m+1))
    change S.trajectory ω m = a 0
    simpa [reverseMarkovBlock] using he
  have hx : P H ≠ 0 := fun h => hd (measure_mono_null hsub h)
  have hD : MeasurableSet D := ((blockMeasurable 0 m).comp S.measurable_trajectory) (measurableSet_singleton a)
  have hH : MeasurableSet H := pivotMeasurable S m (a 0)
  have hF : Measurable F := (blockMeasurable m n).comp S.measurable_trajectory
  have hF₀ : Measurable (fun ω => reverseMarkovBlock 0 n (S.trajectory ω)) :=
    (blockMeasurable 0 n).comp S.measurable_trajectory
  constructor
  · ext C hC
    rw [Measure.map_apply hF hC, Measure.map_apply hF hC]
    let B := F ⁻¹' C
    have hind : P[B ∩ D | H] = P[B | H] * P[D | H] :=
      weakMarkov_reverse_blocks_independent S m n (a 0) hx {a} C
    have hmul := congrArg (· * P H) hind
    rw [mul_assoc, cond_mul_eq_inter hH (B ∩ D) P, cond_mul_eq_inter hH D P] at hmul
    have hsets : H ∩ (B ∩ D) = D ∩ B := by
      ext ω
      exact ⟨fun h => ⟨h.2.2,h.2.1⟩, fun h => ⟨hsub h.1,h.2,h.1⟩⟩
    rw [hsets, Set.inter_eq_right.mpr hsub] at hmul
    change P[B | D] = P[B | H]
    calc
      _ = P (D ∩ B)/P D := by rw [cond_apply hD, div_eq_mul_inv, mul_comm]
      _ = _ := by rw [hmul, ENNReal.mul_div_cancel_right hd (measure_ne_top _ _)]
  · ext C hC
    rw [Measure.map_apply hF hC, Measure.map_apply hF₀ hC]
    exact (weakMarkov_reverse_future_law S m n (a 0) hx C).trans
      (weakMarkov_reverse_future_law S 0 n (a 0) h0 C).symm

omit [Countable E] in
/-- If the initial distribution assigns zero mass to the pivot, the
totalized original time-zero event conditional has zero mass even on
the sure event, whereas conditioning on an occupied later pivot gives one. -/
theorem weakMarkov_null_initial_pivot (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0)
    (h0 : S.measure {ω | S.trajectory ω 0 = x} = 0) :
    S.measure[Set.univ | {ω | S.trajectory ω m = x}] = 1 ∧
      S.measure[Set.univ | {ω | S.trajectory ω 0 = x}] = 0 := by
  let := S.probability
  simp [cond_apply (pivotMeasurable S m x), cond_apply (pivotMeasurable S 0 x), h0,
    ENNReal.inv_mul_cancel hx (measure_ne_top _ _)]

end ProSto.Markov
