import ProSto.Markov.IndependentProductCoordinateLaws
import ProSto.Markov.AperiodicIndependentProductRecurrence

/-! Source `cv-aper`: the exact meeting-time slice calculation. At T_C=k
and common state z, the future coordinate law is the product chain from
(z,z). No pathwise equality after the meeting is asserted or used. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def independentMeetingEndpointSlice (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (k : ℕ) (z : E) : Set (Ω×Ω') :=
  {ω | independentMeetingTime S R ω=(k : WithTop ℕ) ∧ independentProductTrajectory S R ω k=(z,z)}

/-- Literal source conditional-future factorization, expressed without
conditioning division so zero-mass meeting/endpoint events remain valid. -/
theorem independentMeeting_slice_coordinate_factorization
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (k n : ℕ) (hkn : k≤n) (z : E) (coord : E×E → E) (hcoord : Measurable coord)
    (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | ω∈independentMeetingEndpointSlice S R k z ∧
      coord (independentProductTrajectory S R ω n)∈C} =
      (S.measure.prod R.measure) (independentMeetingEndpointSlice S R k z) *
        (canonicalSourceLawFrom (independentProductKernel S.transition)
          (independentProductKernel_row_sum S.transition S.transition_row_sum) (z,z)).measure
            {η | coord (η (n-k))∈C} := by
  let Z := independentProductSourceProcess S R hK
  let T := independentMeetingTime S R
  have hT : IsStoppingTime (sourceMarkovProcessFiltration Z) T := independentMeetingTime_isStoppingTime S R hK
  let A : Set (Ω×Ω') := {ω | T ω=(k : WithTop ℕ)}
  have hA : MeasurableSet[hT.measurableSpace] A := hT.measurableSet_eq' k
  let D : Set (ℕ → E×E) := {η | coord (η (n-k))∈C}
  have hD : MeasurableSet D := hC.preimage (hcoord.comp (measurable_pi_apply (n-k)))
  have hh := congrArg (fun ν : Measure (ℕ → E×E) => ν D)
    (sourceMarkov_unnormalized_stopped_image Z T hT (z,z) A hA)
  have hm := measurable_generalPathRandomTimeShift Z.trajectory (sourceMarkovProcess_coordinate_measurable Z) T hT (z,z)
  rw [Measure.map_apply hm hD, Measure.restrict_apply (hm hD), Measure.smul_apply, smul_eq_mul] at hh
  have heH : generalPathStoppedAtEndpoint Z.trajectory T A (z,z)=independentMeetingEndpointSlice S R k z := by
    ext ω
    constructor
    · rintro ⟨hω,hend⟩
      obtain ⟨t,ht,hstate⟩ := Set.mem_iUnion.mp hend
      have htk : t=k := WithTop.coe_injective (ht.symm.trans hω)
      subst t
      exact ⟨hω,hstate⟩
    · rintro ⟨hω,hstate⟩
      exact ⟨hω,Set.mem_iUnion.mpr ⟨k,hω,hstate⟩⟩
  have heB : sourceMarkovStoppedShift Z T (z,z) ⁻¹' D ∩ generalPathStoppedAtEndpoint Z.trajectory T A (z,z) =
      {ω | ω∈independentMeetingEndpointSlice S R k z ∧ coord (independentProductTrajectory S R ω n)∈C} := by
    rw [heH]
    ext ω
    constructor
    · rintro ⟨hfuture,hω⟩
      have hshift : sourceMarkovStoppedShift Z T (z,z) ω (n-k)=independentProductTrajectory S R ω n := by
        simp [sourceMarkovStoppedShift,generalPathRandomTimeShift,T,hω.1,Z,independentProductSourceProcess,Nat.add_sub_of_le hkn]
      exact ⟨hω,by simpa only [Set.mem_preimage,D,Set.mem_setOf_eq,hshift] using hfuture⟩
    · rintro ⟨hω,hfuture⟩
      refine ⟨?_,hω⟩
      change coord (sourceMarkovStoppedShift Z T (z,z) ω (n-k))∈C
      simpa [sourceMarkovStoppedShift,generalPathRandomTimeShift,T,hω.1,Z,independentProductSourceProcess,Nat.add_sub_of_le hkn] using hfuture
  rw [heB,heH] at hh
  exact hh

/-- Equal post-meeting contributions on each actual finite meeting/endpoint
slice, derived from equality in law of the two future coordinates. -/
theorem independentMeeting_endpointSlice_equal_contributions
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (k n : ℕ) (hkn : k≤n) (z : E) (C : Set E) (hC : MeasurableSet C) :
    (S.measure.prod R.measure) {ω | ω∈independentMeetingEndpointSlice S R k z ∧
      (independentProductTrajectory S R ω n).1∈C} =
    (S.measure.prod R.measure) {ω | ω∈independentMeetingEndpointSlice S R k z ∧
      (independentProductTrajectory S R ω n).2∈C} := by
  rw [independentMeeting_slice_coordinate_factorization S R hK k n hkn z Prod.fst measurable_fst C hC,
    independentMeeting_slice_coordinate_factorization S R hK k n hkn z Prod.snd measurable_snd C hC,
    canonical_independentProduct_diagonal_coordinate_event S.transition S.transition_row_sum z (n-k) C hC]

end ProSto.Markov
