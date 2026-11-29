import ProSto.Markov.FiniteSetExcursionDurationPath
import ProSto.Markov.FiniteSetExcursionStrongMarkov

/-! `critrecpos`: the actual kth excursion on the event before the actual
trace return is bounded in expectation by the derived uniform F excursion
mean times that event's probability. Stopped-past measurability, endpoint
partition and strong-Markov factorization are all proved. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The event k<S_x is known in the original stopped past at T^k. -/
theorem traceBeforeReturn_stopped_measurable (F : Set E) (root : F) (k : ℕ) :
    MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace]
      {ω : ℕ → E | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} := by
  let B : Set (Fin (k+1) → F) := {a | ∀ i : Fin (k+1),0 < i.val → a i≠root}
  have hm := ((Set.to_countable B).measurableSet).preimage
    (actualFiniteSetTraceInF_prefix_stopped_measurable F root k)
  convert hm using 1
  ext ω
  change beforeReturnTime (actualFirstReturn root) k (actualFiniteSetTraceInF F root ω) ↔
    ∀ i : Fin (k+1),0 < i.val → actualFiniteSetTraceInF F root ω i.val≠root
  rw [before_actualFirstReturn_iff]
  constructor
  · intro h i hi
    exact h i.val hi (by omega)
  · intro h i hi hik
    exact h ⟨i,by omega⟩ hi

theorem actualFiniteSetExcursionDuration_measurable (F : Set E) (root : F) (k : ℕ) :
    Measurable (actualFiniteSetExcursionDuration F root k) := by
  have hm : Measurable (returnTimeCount (actualFirstPositiveSetHit F)) := by
    unfold returnTimeCount
    exact Measurable.tsum fun n => Measurable.ite
      (measurableSet_before_actualFirstPositiveSetHit F n) measurable_const measurable_const
  exact hm.comp (measurable_constructCmRandomTimeShift _
    (actualSuccessiveSetReturnTime_isStoppingTime F k) root.val)

/-- The source excursion bound, including null endpoint events, for the
literal inter-return observable and the literal before-trace-return event. -/
theorem actualFiniteSetExcursion_expectation_le
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y<⊤) (root : F)
    (M : ℝ≥0∞) (hM : ∀ y∈F,canonicalMeanPositiveSetHit K hK F y≤M) (k : ℕ) :
    (∫⁻ ω,if beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω then
      actualFiniteSetExcursionDuration F root k ω else 0
      ∂(canonicalSourceLawFrom K hK root).measure)≤
      M*(canonicalSourceLawFrom K hK root).measure
        {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω} := by
  let S := finiteSetCanonicalSourceProcess K hK root
  let T := actualSuccessiveSetReturnTime F k
  have hT := actualSuccessiveSetReturnTime_isStoppingTime F k
  have hTS : IsStoppingTime (sourceMarkovProcessFiltration S) T := hT
  let A : Set (ℕ → E) := {ω | beforeReturnTime (actualFiniteSetTraceFirstReturn F root) k ω}
  have hA : MeasurableSet[hTS.measurableSpace] A := traceBeforeReturn_stopped_measurable F root k
  let U := actualFiniteSetExcursionDuration F root k
  have hU : Measurable U := actualFiniteSetExcursionDuration_measurable F root k
  let H (y : F) := generalPathStoppedAtEndpoint S.trajectory T A y.val
  have hH (y : F) : MeasurableSet (H y) := hTS.measurableSpace_le _
    (measurableSet_generalPathStoppedAtEndpoint S.trajectory
      (sourceMarkovProcess_coordinate_measurable S) T hTS A hA y)
  have hgood := canonical_successiveSetReturns_finite_ae K hK F hmean root
  have hfactor (y : F) : (∫⁻ ω in H y,U ω ∂S.measure)=
      S.measure (H y)*canonicalMeanPositiveSetHit K hK F y := by
    calc
      _=∫⁻ ω in H y,returnTimeCount (actualFirstPositiveSetHit F)
          (sourceMarkovStoppedShift S T y.val ω) ∂S.measure := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hH y)] with ω hω
        obtain ⟨t,ht,_⟩ := Set.mem_iUnion.mp hω.2
        have he : constructCmRandomTimeShift T root.val ω=sourceMarkovStoppedShift S T y.val ω := by
          funext i
          simp [constructCmRandomTimeShift,sourceMarkovStoppedShift,generalPathRandomTimeShift,
            S,finiteSetCanonicalSourceProcess,ht]
        exact congrArg (returnTimeCount (actualFirstPositiveSetHit F)) he
      _=_ := sourceMarkov_positiveSetExcursion_integral S T hTS A hA y F
  have hdisj : Pairwise (fun y z : F => Disjoint (H y) (H z)) := by
    intro y z hyz
    rw [Set.disjoint_left]
    intro ω hy hz
    obtain ⟨t,ht,hyt⟩ := Set.mem_iUnion.mp hy.2
    obtain ⟨s,hs,hzs⟩ := Set.mem_iUnion.mp hz.2
    have hts : t=s := WithTop.coe_injective (ht.symm.trans hs)
    subst s
    exact hyz (Subtype.ext (hyt.symm.trans hzs))
  have hUnion : (⋃ y : F,H y)=ᵐ[S.measure] A := by
    filter_upwards [hgood] with ω hω
    apply propext
    constructor
    · intro h
      obtain ⟨y,hy⟩ := Set.mem_iUnion.mp h
      exact hy.1
    · intro ha
      obtain ⟨t,ht,htF⟩ := hω k
      refine Set.mem_iUnion.mpr ⟨⟨ω t,htF⟩,ha,Set.mem_iUnion.mpr ⟨t,?_,rfl⟩⟩
      simp only [T,actualSuccessiveSetReturnTime,ht]
  have hsumMass : (∑' y : F,S.measure (H y))=S.measure A := by
    rw [← measure_iUnion hdisj hH,measure_congr hUnion]
  have hsplit : A.indicator U=ᵐ[S.measure] fun ω => ∑' y : F,(H y).indicator U ω := by
    filter_upwards [hgood,hUnion] with ω hω hunion
    by_cases ha : ω∈A
    · obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (Eq.mpr hunion ha)
      rw [Set.indicator_of_mem ha]
      symm
      rw [tsum_eq_single y]
      · exact Set.indicator_of_mem hy U
      · intro z hzy
        have hn : ω∉H z := fun hz => Set.disjoint_left.mp (hdisj hzy) hz hy
        simp [Set.indicator,hn]
    · rw [show A.indicator U ω=0 from by simp [Set.indicator,ha]]
      symm
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      have hn : ω∉H y := fun hy => ha hy.1
      simp [Set.indicator,hn]
  change (∫⁻ ω,A.indicator U ω ∂S.measure)≤M*S.measure A
  rw [lintegral_congr_ae hsplit,lintegral_tsum
    (fun y => (hU.indicator (hH y)).aemeasurable)]
  simp_rw [lintegral_indicator (hH _),hfactor]
  calc
    (∑' y : F,S.measure (H y)*canonicalMeanPositiveSetHit K hK F y)≤
        ∑' y : F,M*S.measure (H y) := by
      apply ENNReal.tsum_le_tsum
      intro y
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM y y.prop) (show 0≤S.measure (H y) from bot_le)
    _=M*(∑' y : F,S.measure (H y)) := ENNReal.tsum_mul_left
    _=M*S.measure A := by rw [hsumMass]

end ProSto.Markov
