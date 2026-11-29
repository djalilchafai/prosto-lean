import ProSto.Markov.RecurrentStateOccupationFrequency
import ProSto.Markov.OccupationFrequencyFinitePrefix
import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.CanonicalInitialRestrictionAndPowers

/-! Source `ergoret`: restore the finite initial entrance, then remove the
initial-state conditioning by the countable initial-state partition. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Countable initial-state conditioning transports any canonical almost-sure
path property to every primitive source chain with arbitrary initial law. -/
theorem sourceMarkov_ae_of_canonical_all_starts
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (default : E) (p : (ℕ → E) → Prop)
    (hp : ∀ z, ∀ᵐ η ∂(canonicalSourceLawFrom S.transition S.transition_row_sum z).measure, p η) :
    ∀ᵐ ω ∂S.measure, p (S.trajectory ω) := by
  let L := canonicalSourceLaw S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum default
  have hl : ∀ᵐ η ∂L.measure, p η := by
    have hy (y : E) : ∀ᵐ η ∂L.measure, η 0 = y → p η := by
      have hr : ∀ᵐ η ∂L.measure.restrict {η | η 0 = y}, p η := by
        rw [show L.measure.restrict {η | η 0 = y} =
          S.initialLaw y • (canonicalSourceLawFrom S.transition S.transition_row_sum y).measure from
          canonicalSourceLaw_restrict_initial S.initialLaw S.initialLaw_sum
            S.transition S.transition_row_sum default y]
        exact Measure.ae_smul_measure (hp y) _
      exact (ae_restrict_iff' ((measurableSet_singleton y).preimage (measurable_pi_apply 0))).mp hr
    filter_upwards [ae_all_iff.mpr hy] with η hη
    exact hη (η 0) rfl
  have hm := sourceMarkovProcess_map_eq_canonical S default
  have hpmap : ∀ᵐ η ∂Measure.map S.trajectory S.measure, p η := by
    rw [hm]
    exact hl
  exact ae_of_ae_map S.measurable_trajectory.aemeasurable hpmap

/-- Canonical frequency from an arbitrary state that almost surely reaches
the recurrent target. Only recurrence and the actual hitting probability
one are needed at this stage; irreducibility will supply the latter. -/
theorem canonical_recurrent_occupation_frequency_of_hits
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x y : E)
    (hrec : sourceStateRecurrent K hK x) (hhit : canonicalReturnProbability K hK y x = 1) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      Tendsto (fun n => (singletonVisitCount x ω n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
  let S := finiteSetCanonicalSourceProcess K hK y
  let T := actualPositiveHitTime x
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T := actualPositiveHitTime_isStoppingTime x
  letI := S.probability
  have ha : ∀ᵐ ω ∂S.measure, ω ∈ sourceMarkovEndpointEvent S T x := by
    have hev : ∀ᵐ ω ∂S.measure, ω ∈ firstHitAtYEvent (actualFirstReturn x) x := by
      apply (mem_ae_iff_prob_eq_one (firstHitAtYEvent_measurable actualFirstReturn x actualFirstReturn_isFirstHitFamily)).mpr
      exact hhit
    filter_upwards [hev] with ω hω
    obtain ⟨t, ht, hx⟩ := hω
    exact ⟨Set.mem_univ _, Set.mem_iUnion.mpr ⟨t, by simp [T, actualPositiveHitTime, ht], hx⟩⟩
  have hmap := (sourceMarkov_regeneration_of_endpoint_ae S T hT x ha).1
  have hshift : Measurable (sourceMarkovStoppedShift S T x) :=
    measurable_generalPathRandomTimeShift S.trajectory (sourceMarkovProcess_coordinate_measurable S) T hT x
  have hg : ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => (singletonVisitCount x (sourceMarkovStoppedShift S T x ω) n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
    have hpmap : ∀ᵐ η ∂Measure.map (sourceMarkovStoppedShift S T x) S.measure,
        Tendsto (fun n => (singletonVisitCount x η n : ℝ)/(n : ℝ)) atTop
          (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
      rw [hmap]
      exact canonical_recurrent_state_occupation_frequency K hK x hrec
    exact ae_of_ae_map hshift.aemeasurable hpmap
  filter_upwards [ha, hg] with ω hω hfreq
  obtain ⟨t, ht, _⟩ := Set.mem_iUnion.mp hω.2
  have hs : sourceMarkovStoppedShift S T x ω = fun i => ω (t+i) := by
    funext i
    simp [sourceMarkovStoppedShift, generalPathRandomTimeShift, ht, S, finiteSetCanonicalSourceProcess]
  rw [hs] at hfreq
  exact singletonVisitFrequency_of_shift x ω t _ hfreq

end ProSto.Markov
