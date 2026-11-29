import ProSto.Markov.DirichletSourceFirstStepLaw
import ProSto.Markov.AbsorptionFullSourceTheorem
import ProSto.Markov.SourceClosedSetAbsorbingState
import ProSto.Markov.SourceIrreducibleClassPartition

/-! Entrance and absorption, and the point-start hitting probability and mean,
in the Markov chapter at lines 1209–1221. -/

open MeasureTheory Set
open scoped ENNReal
namespace ProSto.Markov

variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω]

/-- On the original space, membership in a closed set at time n is
equivalent, simultaneously in n, to the first entrance having occurred. -/
theorem closed_target_absorbs_at_entrance (S : SourceMarkovProcess Ω E) (F : Set E)
    (hc : sourceKernelClassClosed S.transition S.transition_row_sum F) :
    ∀ᵐ ω ∂S.measure, ∀ n : ℕ,
      (sourcePathFirstHit F (S.trajectory ω) ≤ n ↔ S.trajectory ω n ∈ F) ∧
      sourcePathFirstHit F (S.trajectory ω) =
        sInf ((fun k : ℕ => (k : WithTop ℕ)) '' {k | S.trajectory ω k ∈ F}) := by
  filter_upwards [sourceMarkov_closedSet_absorbing_source S F hc] with ω hstay n
  refine ⟨?_,by simpa only [Nat.zero_le, true_and] using (firstPassage_display S.trajectory F ω).2⟩
  rw [← not_lt,sourcePathFirstHit_survival,not_not]
  constructor
  · rintro ⟨i, hi, hx⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact hstay i m hx
  · exact fun h => ⟨n,le_rfl,h⟩

/-- Every recurrence class has the absorption property on the original chain. -/
theorem recurrent_target_absorbs_at_entrance (S : SourceMarkovProcess Ω E) (F : Set E)
    (hr : sourceIsRecurrenceClass S.transition S.transition_row_sum F) :
    ∀ᵐ ω ∂S.measure, ∀ n : ℕ,
      sourcePathFirstHit F (S.trajectory ω) ≤ n ↔ S.trajectory ω n ∈ F := by
  have hc := (source_recurrenceClass_criterion_and_closed _ _ F).2 hr
  filter_upwards [closed_target_absorbs_at_entrance S F hc] with ω h n using (h n).1

variable (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1) (F : Set E)

omit [DecidableEq E] in
/-- Both state-indexed vectors are computed on the canonical chain started at x.
The mean is an extended expectation, including infinity on non-hitting paths. -/
theorem canonical_entrance_probability_mean (x : E) :
    let P := (canonicalSourceLawFrom K hK x).measure
    sourceFirstHitProbability K hK F x = P {w | sourcePathFirstHit F w < ⊤} ∧
      sourceFirstHitMean K hK F x = ∫⁻ w, ENat.toENNReal (sourcePathFirstHit F w) ∂P := by
  dsimp only
  rw [sourceDirichlet_canonical_eq_IT]
  exact ⟨rfl,rfl⟩

omit [DecidableEq E] in
/-- The two vector values belong to the claimed closed ranges. -/
theorem canonical_entrance_vector_ranges (x : E) :
    sourceFirstHitProbability K hK F x ∈ Icc 0 1 ∧
      sourceFirstHitMean K hK F x ∈ Icc 0 ⊤ := by
  exact ⟨⟨zero_le,prob_le_one⟩,⟨zero_le,le_top⟩⟩

/-- For x outside F, replacing time-zero entrance by positive entrance in
the extended expectation gives the same mean. -/
theorem canonical_entrance_mean_outside (x : E) (hx : x ∉ F) :
    sourceFirstHitMean K hK F x =
      ∫⁻ w, ENat.toENNReal (actualPositiveSetHitTime F w) ∂(canonicalSourceLawFrom K hK x).measure := by
  rw [(canonical_entrance_probability_mean K hK F x).2]
  let := (canonicalSourceLawFrom K hK x).probability
  have h0 : ∀ᵐ w ∂(canonicalSourceLawFrom K hK x).measure, w 0 = x := by
    rw [ae_iff]
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).2
    rw [canonicalSourceLawFrom_marginal]
    simp [countableKernelPower]
  apply lintegral_congr_ae
  filter_upwards [h0] with w hw
  rw [firstPassage_eq_outside w F (hw ▸ hx)]

/-- From a disjoint closed set, hitting has probability zero and extended
mean infinity at every starting state in that set. -/
theorem disjoint_closed_set_entrance_values (G : Set E) (hc : sourceKernelClassClosed K hK G)
    (hd : Disjoint G F) (x : E) (hx : x ∈ G) :
    sourceFirstHitProbability K hK F x = 0 ∧ sourceFirstHitMean K hK F x = ⊤ := by
  let P := (canonicalSourceLawFrom K hK x).measure
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have hnever : ∀ᵐ w ∂P, sourcePathFirstHit F w = ⊤ := by
    filter_upwards [(sourceClosedSet_iff_canonical_absorbing_source K hK G).1 hc x hx] with w hw
    exact (sourcePathFirstHit_eq_top_iff F w).2 (fun ⟨n,hn⟩ => Set.disjoint_left.mp hd (hw n) hn)
  obtain ⟨hp,hm⟩ := canonical_entrance_probability_mean K hK F x
  rw [hp,hm]
  constructor
  · have h := hnever.mono (fun w hw => show ¬sourcePathFirstHit F w < ⊤ by simp [hw])
    simpa only [ae_iff,not_not] using h
  · change ∫⁻ w, ENat.toENNReal (sourcePathFirstHit F w) ∂P = ⊤
    have eq : (fun w => ENat.toENNReal (sourcePathFirstHit F w)) =ᵐ[P] (fun _ => ⊤) :=
      hnever.mono fun w hw => (congrArg ENat.toENNReal hw).trans ENat.toENNReal_top
    rw [lintegral_congr_ae eq]
    simp

/-- The recurrent states outside a recurrence class form such a disjoint
closed set, and their hitting probabilities and means take the stated values. -/
theorem recurrent_complement_entrance_values (hr : sourceIsRecurrenceClass K hK F) :
    let G := {x | sourceStateRecurrent K hK x} \ F
    sourceKernelClassClosed K hK G ∧ Disjoint G F ∧
      ∀ x ∈ G, sourceFirstHitProbability K hK F x = 0 ∧ sourceFirstHitMean K hK F x = ⊤ := by
  let G := {x | sourceStateRecurrent K hK x} \ F
  have hd : Disjoint G F := Set.disjoint_sdiff_left
  have hc : sourceKernelClassClosed K hK G := by
    apply (closedSet_iff_no_exit_edge K hK G).2
    intro x hx y hy
    by_contra hp
    have hclass := sourceRecurrentClass_closed K hK x hx.1
    have hcomm : y ∈ sourceCommunicationClass K x := by
      by_contra hy'
      exact hp ((closedSet_iff_no_exit_edge K hK _).1 hclass x (sourceCommunicationClass_self K x) y hy')
    apply hy
    refine ⟨(sourceStateRecurrent_iff_communicates K hK hcomm).1 hx.1,?_⟩
    rintro hyF
    obtain ⟨⟨z,rfl⟩,_⟩ := hr
    exact hx.2 (sourceKernelCommunicates_trans K hyF (sourceKernelCommunicates_symm K hcomm))
  exact ⟨hc,hd,disjoint_closed_set_entrance_values K hK F G hc hd⟩

end ProSto.Markov
