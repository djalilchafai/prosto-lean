import ProSto.Markov.SourceDiscreteJumpSimulation
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.MeanVisitsCanonicalSourceLaw

/-! The archived jump-algorithm sentence in `ch-poisson.tex`, lines 146–147.
The recursion on finite words constructs a unique trajectory measure, with its
unfinished last holding time retained. Sparse jump marks decode on path space. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open ProSto.Markov

noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The initial state and the marked jump times. A missing mark is a holding step. -/
def discreteTrajectoryJumpMarks (w : ℕ → E) : E × (ℕ → (Unit ⊕ E)) :=
  (w 0, fun n => if w (n+1) = w n then Sum.inl () else Sum.inr (w (n+1)))

/-- At a marked jump move to its state; at every other observation keep the current state. -/
def discreteTrajectoryFromMarks (z : E × (ℕ → (Unit ⊕ E))) : ℕ → E
  | 0 => z.1
  | n+1 => (z.2 n).elim (fun _ => discreteTrajectoryFromMarks z n) id

theorem discrete_trajectory_jump_codec :
    Measurable (discreteTrajectoryJumpMarks (E := E)) ∧
    Measurable (discreteTrajectoryFromMarks (E := E)) ∧
    ∀ w : ℕ → E, discreteTrajectoryFromMarks (discreteTrajectoryJumpMarks w) = w := by
  let : MeasurableSingletonClass (Unit ⊕ E) := ⟨fun x => by
    cases x with
    | inl u => simpa using (show MeasurableSet (Sum.inl '' {u} : Set (Unit ⊕ E)) from
        (measurableSet_singleton u).inl_image)
    | inr y => simpa using (show MeasurableSet (Sum.inr '' {y} : Set (Unit ⊕ E)) from
        (measurableSet_singleton y).inr_image)⟩
  have hpair (n : ℕ) : Measurable (fun w : ℕ → E => (w n,w (n+1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))
  have he : Measurable (discreteTrajectoryJumpMarks (E := E)) := by
    apply (measurable_pi_apply 0).prodMk
    apply Measurable.of_eval
    intro n
    exact (measurable_of_countable (fun z : E × E => if z.2=z.1 then Sum.inl () else Sum.inr z.2)).comp (hpair n)
  have hd : Measurable (discreteTrajectoryFromMarks (E := E)) := by
    apply Measurable.of_eval
    intro n
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      exact (measurable_of_countable (fun z : (Unit ⊕ E) × E => z.1.elim (fun _ => z.2) id)).comp
        (((measurable_pi_apply n).comp measurable_snd).prodMk ih)
  refine ⟨he,hd,fun w => funext fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if w (n+1)=w n then Sum.inl () else Sum.inr (w (n+1))).elim
      (fun _ => discreteTrajectoryFromMarks (discreteTrajectoryJumpMarks w) n) id = w (n+1)
    rw [ih]
    split_ifs with h <;> simp_all

/-- The prescribed initial mass and transition rows determine a unique probability
measure by the event-driven finite-word recursion alone. No trajectory law or
realization is assumed in constructing this measure. -/
theorem archived_discrete_jump_law_exists_unique (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃! P : Measure (ℕ → E), IsProbabilityMeasure P ∧
      ∀ (w : ℕ → E) (n : ℕ), let r := discreteWordRuns K hK w n
        P {z | ∀ i : Fin (n+1), z i = w i} = ν (w 0) * (r.1 * K (w n) (w n) ^ r.2) := by
  classical
  have hne : Nonempty E := by
    by_contra! h
    simp at hν
  let L := canonicalSourceLaw ν hν K hK (Classical.choice hne)
  let S := sourceMarkovProcess_of_trajectory_law L.measure L.probability id measurable_id L Measure.map_id
  refine ⟨L.measure,⟨L.probability,fun w n => discrete_jump_simulation_word_law S w n⟩,?_⟩
  intro Q hQ
  let : IsProbabilityMeasure Q := hQ.1
  have h := discrete_jump_simulation_law_unique S Q (fun n w => w n) (fun n => measurable_pi_apply n) hQ.2
  change Q.map id = L.measure.map id at h
  simpa only [Measure.map_id] using h

/-- The constructed path law is the pushforward of a probability law on the actual
marked jumps and their times. An absorbing visit entails one terminal infinite
hold on a common full-measure event. -/
theorem archived_discrete_jump_law_from_marks (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) :
    ∃ (Λ : Measure (E × (ℕ → (Unit ⊕ E)))) (_ : IsProbabilityMeasure Λ),
      let P := Λ.map discreteTrajectoryFromMarks
      IsProbabilityMeasure P ∧ P.map discreteTrajectoryJumpMarks = Λ ∧
      (∀ (w : ℕ → E) (n : ℕ), let r := discreteWordRuns K hK w n
        P {z | ∀ i : Fin (n+1), z i = w i} = ν (w 0) * (r.1 * K (w n) (w n) ^ r.2)) ∧
      ∀ᵐ w ∂P, ∀ t, K (w t) (w t) = 1 → ∀ j, w (t+j) = w t := by
  classical
  have hne : Nonempty E := by
    by_contra! h
    simp at hν
  let L := canonicalSourceLaw ν hν K hK (Classical.choice hne)
  let : IsProbabilityMeasure L.measure := L.probability
  let S := sourceMarkovProcess_of_trajectory_law L.measure L.probability id measurable_id L Measure.map_id
  obtain ⟨he,hd,hde⟩ := discrete_trajectory_jump_codec (E := E)
  let Λ := L.measure.map discreteTrajectoryJumpMarks
  let : IsProbabilityMeasure Λ := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr L.probability
  have hP : Λ.map discreteTrajectoryFromMarks = L.measure := by
    rw [show Λ = _ from rfl,Measure.map_map hd he,
      show discreteTrajectoryFromMarks ∘ discreteTrajectoryJumpMarks = (id : (ℕ → E) → _) from funext hde,
      Measure.map_id]
  refine ⟨Λ,inferInstance,?_⟩
  dsimp only
  rw [hP]
  refine ⟨L.probability,rfl,fun w n => discrete_jump_simulation_word_law S w n,?_⟩
  exact (discrete_jump_times_absorbing_ae S).mono fun w hw t ht j => (hw t ht).1 j

end ProSto.Poisson
