import ProSto.Markov.IndependentMeetingSliceFactorization

/-! Source `cv-aper`: sum the derived equality of the X and Y contributions
on T_C=k over common endpoint and k≤n. Independent copies may separate again;
only their actual post-meeting contributions agree in law. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem independentMeetingEndpointSlice_measurable
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (k : ℕ) (z : E) : MeasurableSet (independentMeetingEndpointSlice S R k z) := by
  have ht := independentMeetingTime_isStoppingTime S R hK
  exact ((measurableSet_singleton (k : WithTop ℕ)).preimage ht.measurable').inter
    ((measurableSet_singleton (z,z)).preimage ((measurable_pi_apply k).comp (independentProductTrajectory_measurable S R)))

/-- Partition one meeting slice by its actual common endpoint. -/
theorem independentMeeting_slice_partition
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (k n : ℕ) (coord : E×E → E) (hcoord : Measurable coord) (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω=(k : WithTop ℕ) ∧
      coord (independentProductTrajectory S R ω n)∈C} =
      ∑' z : E, (S.measure.prod R.measure) {ω | ω∈independentMeetingEndpointSlice S R k z ∧
        coord (independentProductTrajectory S R ω n)∈C} := by
  let H (z : E) : Set (Ω×Ω') := {ω | ω∈independentMeetingEndpointSlice S R k z ∧
    coord (independentProductTrajectory S R ω n)∈C}
  have he : {ω | independentMeetingTime S R ω=(k : WithTop ℕ) ∧
      coord (independentProductTrajectory S R ω n)∈C} = ⋃ z : E, H z := by
    ext ω
    constructor
    · rintro ⟨ht,hfuture⟩
      have hdiag := ((sourcePathFirstHit_eq_coe_iff couplingDiagonal (independentProductTrajectory S R ω) k).mp ht).1
      change (independentProductTrajectory S R ω k).1=(independentProductTrajectory S R ω k).2 at hdiag
      apply Set.mem_iUnion.mpr
      refine ⟨(independentProductTrajectory S R ω k).1, ⟨ht,?_⟩, hfuture⟩
      exact Prod.ext rfl hdiag.symm
    · intro h
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h
      exact ⟨hz.1.1,hz.2⟩
  have hdisj : Pairwise (fun z w : E => Disjoint (H z) (H w)) := by
    intro z w hzw
    rw [Set.disjoint_left]
    intro ω hz hw
    exact hzw (congrArg Prod.fst (hz.1.2.symm.trans hw.1.2))
  have hH (z : E) : MeasurableSet (H z) :=
    (independentMeetingEndpointSlice_measurable S R hK k z).inter
      (hC.preimage (hcoord.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))))
  rw [he,measure_iUnion hdisj hH]

theorem independentMeeting_slice_equal_contributions
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (k n : ℕ) (hkn : k≤n) (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω=(k : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).1∈C} =
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω=(k : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).2∈C} := by
  rw [independentMeeting_slice_partition S R hK k n Prod.fst measurable_fst C hC,
    independentMeeting_slice_partition S R hK k n Prod.snd measurable_snd C hC]
  apply tsum_congr
  intro z
  exact independentMeeting_endpointSlice_equal_contributions S R hK k n hkn z C hC

/-- Partition the actual event T_C≤n by all its finite meeting times. -/
theorem independentMeeting_before_partition
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (n : ℕ) (coord : E×E → E) (hcoord : Measurable coord) (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      coord (independentProductTrajectory S R ω n)∈C} =
      ∑' k : Fin (n+1), (S.measure.prod R.measure) {ω | independentMeetingTime S R ω=(k.val : WithTop ℕ) ∧
        coord (independentProductTrajectory S R ω n)∈C} := by
  let H (k : Fin (n+1)) : Set (Ω×Ω') := {ω | independentMeetingTime S R ω=(k.val : WithTop ℕ) ∧
    coord (independentProductTrajectory S R ω n)∈C}
  have he : {ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      coord (independentProductTrajectory S R ω n)∈C} = ⋃ k : Fin (n+1), H k := by
    ext ω
    constructor
    · rintro ⟨hle,hfuture⟩
      cases ht : independentMeetingTime S R ω with
      | top => simp [ht] at hle
      | coe k =>
        have hkn : k≤n := by exact_mod_cast (show (k : WithTop ℕ)≤(n : WithTop ℕ) by simpa [ht] using hle)
        exact Set.mem_iUnion.mpr ⟨⟨k,by omega⟩,ht,hfuture⟩
    · intro h
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp h
      refine ⟨?_,hk.2⟩
      rw [hk.1]
      exact_mod_cast (show k.val≤n by omega)
  have hdisj : Pairwise (fun k j : Fin (n+1) => Disjoint (H k) (H j)) := by
    intro k j hkj
    rw [Set.disjoint_left]
    intro ω hk hj
    exact hkj (Fin.ext (WithTop.coe_injective (hk.1.symm.trans hj.1)))
  have ht := independentMeetingTime_isStoppingTime S R hK
  have hH (k : Fin (n+1)) : MeasurableSet (H k) :=
    ((measurableSet_singleton (k.val : WithTop ℕ)).preimage ht.measurable').inter
      (hC.preimage (hcoord.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))))
  rw [he,measure_iUnion hdisj hH]

/-- The printed cancellation after the meeting, for every measurable test
set, summed over every finite meeting-time slice. -/
theorem independentMeeting_post_contributions_equal
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (n : ℕ) (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).1∈C} =
    (S.measure.prod R.measure) {ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).2∈C} := by
  rw [independentMeeting_before_partition S R hK n Prod.fst measurable_fst C hC,
    independentMeeting_before_partition S R hK n Prod.snd measurable_snd C hC]
  apply tsum_congr
  intro k
  exact independentMeeting_slice_equal_contributions S R hK k.val n (by omega) C hC

end ProSto.Markov
