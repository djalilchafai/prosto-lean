import ProSto.Markov.SourcePositiveNullCommunicationClasses
import ProSto.Markov.SourceClosedClassInvariantReduction
import ProSto.Markov.FiniteSourceClassInvariantLaw

/-! Closed classes, their size and their supported invariant laws,
French Markov lines 1954–1965. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem recurrent_class_positive_or_null (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (C : Set E) (hc : sourceIsRecurrenceClass K hr C) :
    ((∀ z ∈ C, chapterPositiveRecurrent K hr z) ∨ (∀ z ∈ C, chapterNullRecurrent K hr z)) ∧
    ¬ ((∀ z ∈ C, chapterPositiveRecurrent K hr z) ∧ (∀ z ∈ C, chapterNullRecurrent K hr z)) := by
  obtain ⟨x,hx⟩ := hc.1
  have hi : x∈C := hx ▸ sourceCommunicationClass_self K x
  have all (z) (hz : z∈C) := positive_and_null_recurrence_class_properties K hr (x:=x) (y:=z) (show z∈sourceCommunicationClass K x from hx.symm ▸ hz)
  have h := recurrent_finite_infinite_mean_cases K hr x (hc.2 x hi)
  refine ⟨?_,fun hh => (h.2.2.mp (hh.1 x hi)) (hh.2 x hi)⟩
  by_cases hp : chapterPositiveRecurrent K hr x
  · exact Or.inl fun z hz => (all z hz).1.mp hp
  · exact Or.inr fun z hz => (all z hz).2.mp (not_not.mp (mt h.2.2.mpr hp))

private theorem law_gives_finite_mean (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (π : E → ℝ≥0∞) (hm : InvariantENNWeight K π) (hs : ∑' y, π y=1) (x : E) (hp : 0<π x) :
    canonicalMeanReturnTime K hr x < ⊤ := by
  have norm := invariantENNWeight_normalize K π hm x hp.ne' ((probabilityENNWeight_finite_nonzero π hs).1 x)
  have he := canonicalReturnOccupation_le_normalized_invariant K hr x _ norm.1 norm.2
  rw [canonicalMeanReturnTime_eq_tsum]
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum he)
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,hs,one_mul]
  exact (ENNReal.inv_ne_top.mpr hp.ne').lt_top

theorem closed_positive_class_supports_probability (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y,K z y=1)
    (C : Set E) (hc : C ∈ sourceIrreducibleClasses K) (hcl : sourceKernelClassClosed K hr C) :
    ((∀ z∈C, chapterPositiveRecurrent K hr z) ↔
      ∃ π : Measure E, IsProbabilityMeasure π ∧ chapterInvariantMeasure K π ∧ π Cᶜ=0) ∧
    (Finite C → ∀ z∈C, chapterPositiveRecurrent K hr z) := by
  classical
  obtain ⟨hrow,hir,_,_⟩ := closed_class_irreducible_reduction K hr C hc hcl
  have noexit := (closedSet_iff_no_exit_edge K hr C).mp hcl
  have fromSub (w : C → ℝ≥0∞) (hw : InvariantENNWeight (sourceRestrictedKernel K C) w)
      (hs : ∑' y,w y=1) : ∀ z∈C, chapterPositiveRecurrent K hr z := by
    let v := sourceClassWeightExtend C w
    have hv := sourceClassWeightExtend_invariant K C noexit w hw
    have sumv := (sourceClassWeightExtend_sum C w).trans hs
    intro z hz
    have hp := invariantENNWeight_pos_of_irreducible _ w hw (probabilityENNWeight_finite_nonzero w hs).2 hir.2 ⟨z,hz⟩
    have hm := law_gives_finite_mean K hr v hv sumv z (by simpa [v,sourceClassWeightExtend,hz] using hp)
    exact ⟨(sourceStateRecurrent_iff_actual_return K hr z).mpr (canonical_recurrentAt_of_meanReturnTime_lt_top K hr z hm),hm⟩
  refine ⟨⟨fun hpos => ?_,?_⟩,fun hfin => ?_⟩
  · obtain ⟨z,hz⟩ := hir.1
    let x : C := ⟨z,hz⟩
    have hx := hpos z hz
    let w := normalizedReturnOccupation K hr z
    obtain ⟨hw,hs⟩ := normalizedReturnOccupation_invariant_probability K hr z
      ((sourceStateRecurrent_iff_actual_return K hr z).mp hx.1) hx.2
    let π := Measure.sum (fun y => w y • Measure.dirac y)
    have mass (y : E) : π {y}=w y := Measure.sum_smul_dirac_singleton
    have hp : IsProbabilityMeasure π := ⟨by
      change (Measure.sum _) univ=1
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using hs⟩
    letI := hp
    refine ⟨π,hp,⟨NeZero.ne _,fun y => measure_ne_top _ _,fun y => by simpa only [mass] using hw y⟩,?_⟩
    change (Measure.sum _) Cᶜ=0
    rw [Measure.sum_apply _ (Set.to_countable _).measurableSet,ENNReal.tsum_eq_zero]
    intro y
    by_cases hy : y∈C
    · simp [Measure.smul_apply,Measure.dirac_apply,hy]
    · have ho : canonicalReturnOccupationWeight K hr z y=0 := by
        rw [canonicalReturnOccupationWeight,meanVisits_eq_tsum_actualReturnKilledMarginal]
        apply ENNReal.tsum_eq_zero.mpr
        intro n
        apply measure_mono_null (s:=visitBeforeReturnEvent (fun n (ω : ℕ → E) => ω n) (actualFirstReturn z) n y)
          (t:={ω : ℕ → E | ω n=y}) (fun _ h => h.2)
        exact (canonicalSourceLawFrom_marginal K hr z n y).trans (sourceKernel_power_zero_outside K C noexit z hz n y hy)
      simp [w,normalizedReturnOccupation,ho]
  · rintro ⟨π,hp,hm,hs⟩
    have hzero (z : E) (hz : z∉C) : π {z}=0 := measure_mono_null (singleton_subset_iff.mpr hz) hs
    apply fromSub (fun z => π {(z:E)}) (sourceClassWeight_restrict_invariant K C _ hm.2.2 hzero)
    rw [tsum_subtype_eq_of_support_subset (s:=C) (f:=fun z : E => π {z}) (fun z hz => by
      by_contra hn; exact hz (hzero z hn))]
    exact probabilityMeasure_atom_sum π hp
  · letI := hfin
    let x : C := hir.1.some
    obtain ⟨w,hw,_⟩ := (finite_irreducible_positiveRecurrent _ hrow hir.2 x).2.2
    exact fromSub w hw.1 hw.2

theorem geometric_iid_infinite_positive_class :
    let K := iidProbabilityKernel geometricIidMass
    let hr := iidProbabilityKernel_row_sum geometricIidMass geometricIidMass_sum
    sourceCommunicationClass K 0 = univ ∧ (sourceCommunicationClass K 0).Infinite ∧
      sourceKernelClassClosed K hr (sourceCommunicationClass K 0) ∧
      ∀ y ∈ sourceCommunicationClass K 0, chapterPositiveRecurrent K hr y := by
  intro K hr
  have hi := iidProbabilityKernel_irreducible geometricIidMass geometricIidMass_pos
  have hall : sourceCommunicationClass K 0=univ := eq_univ_of_forall fun y => Or.inr ⟨hi 0 y,hi y 0⟩
  have h := geometricIid_infinite_positiveRecurrent
  rw [hall]
  exact ⟨rfl,infinite_univ,(closedSet_iff_no_exit_edge K hr univ).mpr (by simp),fun y _ =>
    ⟨(sourceStateRecurrent_iff_actual_return K hr y).mpr (h.2.1 y),(h.2.2.1 y).1⟩⟩

end ProSto.Markov
