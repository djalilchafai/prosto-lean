import ProSto.Markov.CvAperFullSourceTheorem
import ProSto.Markov.FiniteSourceClassRestriction

/-! Source `cvloiper`: actual measures on a periodic class and their inclusion
in the original state space. Normalization is by the literal positive class
mass; total variation decreases under the inclusion. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def periodicSubtypeMeasure (C : Set E) (ν : Measure E) : Measure C :=
  Measure.sum fun x : C => ν {x.val} • Measure.dirac x

theorem periodicSubtypeMeasure_singleton (C : Set E) (ν : Measure E) (x : C) :
    periodicSubtypeMeasure C ν {x}=ν {x.val} := Measure.sum_smul_dirac_singleton

theorem periodicClass_atom_sum (C : Set E) (ν : Measure E) :
    (∑' x : C, ν {x.val})=ν C := by
  have hdisj : Pairwise (fun x y : C => Disjoint ({x.val} : Set E) {y.val}) := by
    intro x y hxy
    rw [Set.disjoint_singleton]
    exact fun h => hxy (Subtype.ext h)
  have hset : (⋃ x : C, ({x.val} : Set E))=C := by ext y; simp
  rw [← measure_iUnion hdisj (fun x => measurableSet_singleton x.val),hset]

theorem periodicSubtypeMeasure_univ (C : Set E) (ν : Measure E) :
    periodicSubtypeMeasure C ν Set.univ=ν C := by
  rw [periodicSubtypeMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] using periodicClass_atom_sum C ν

/-- Inclusion of the actual subtype measure is the actual restricted measure. -/
theorem periodicSubtypeMeasure_lift (C : Set E) (ν : Measure E) :
    Measure.map (Subtype.val : C → E) (periodicSubtypeMeasure C ν)=ν.restrict C := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton y),
    Measure.restrict_apply (measurableSet_singleton y)]
  by_cases hy : y∈C
  · have he : (Subtype.val : C → E) ⁻¹' {y}={⟨y,hy⟩} := by ext x; simp [Subtype.ext_iff]
    have hi : ({y} : Set E)∩C={y} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hy)
    rw [he,hi,periodicSubtypeMeasure_singleton]
  · have he : (Subtype.val : C → E) ⁻¹' {y}=∅ := by
      ext x
      simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      exact fun h => hy (h ▸ x.prop)
    have hi : ({y} : Set E)∩C=∅ := by ext x; simp [hy]
    rw [he,hi,measure_empty,measure_empty]

theorem periodicSubtypeMeasure_probability (C : Set E) (ν : Measure E) (hν : IsProbabilityMeasure ν)
    (hs : ν Cᶜ=0) : IsProbabilityMeasure (periodicSubtypeMeasure C ν) := by
  letI := hν
  constructor
  rw [periodicSubtypeMeasure_univ]
  have hh := measure_add_measure_compl (μ := ν) (Set.to_countable C).measurableSet
  simpa only [hs,add_zero,measure_univ] using hh

theorem periodicSubtypeMeasure_lift_of_supported (C : Set E) (ν : Measure E) (hs : ν Cᶜ=0) :
    Measure.map (Subtype.val : C → E) (periodicSubtypeMeasure C ν)=ν := by
  rw [periodicSubtypeMeasure_lift]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)

def periodicNormalizedClassMeasure (C : Set E) (μ : Measure E) : Measure C :=
  (μ C)⁻¹ • periodicSubtypeMeasure C μ

def periodicClassLimitMeasure (C : Set E) (μ : Measure E) : Measure E := (μ C)⁻¹ • μ.restrict C

theorem periodicNormalizedClassMeasure_probability (C : Set E) (μ : Measure E)
    (hμ : IsProbabilityMeasure μ) (hC : 0<μ C) : IsProbabilityMeasure (periodicNormalizedClassMeasure C μ) := by
  letI := hμ
  constructor
  rw [periodicNormalizedClassMeasure,Measure.smul_apply,smul_eq_mul,periodicSubtypeMeasure_univ]
  exact ENNReal.inv_mul_cancel hC.ne' (measure_ne_top μ C)

theorem periodicNormalizedClassMeasure_lift (C : Set E) (μ : Measure E) :
    Measure.map (Subtype.val : C → E) (periodicNormalizedClassMeasure C μ)=periodicClassLimitMeasure C μ := by
  rw [periodicNormalizedClassMeasure,Measure.map_smul ((μ C)⁻¹) measurable_subtype_coe.aemeasurable,periodicSubtypeMeasure_lift]
  rfl

/-- Total variation decreases when class laws are viewed on the original E. -/
theorem periodicLift_totalVariation_le (C : Set E) (ν μ : Measure C)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    ProSto.Appendices.sourceTotalVariation (Measure.map (Subtype.val : C → E) ν)
      (Measure.map (Subtype.val : C → E) μ)≤ProSto.Appendices.sourceTotalVariation ν μ := by
  have hbound (A : Set C) : |(ν A).toReal-(μ A).toReal|≤1 := by
    have hn : (ν A).toReal≤1 := by
      have hh : ν A≤1 := by simpa only [measure_univ] using measure_mono (μ := ν) (Set.subset_univ A)
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hh
    have hm : (μ A).toReal≤1 := by
      have hh : μ A≤1 := by simpa only [measure_univ] using measure_mono (μ := μ) (Set.subset_univ A)
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hh
    have hnn : 0≤(ν A).toReal := ENNReal.toReal_nonneg
    have hmn : 0≤(μ A).toReal := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hb : BddAbove (Set.range fun A : Set C => |(ν A).toReal-(μ A).toReal|) :=
    ⟨1,by rintro t ⟨A,rfl⟩; exact hbound A⟩
  let ν' := Measure.map (Subtype.val : C → E) ν
  let μ' := Measure.map (Subtype.val : C → E) μ
  let A := {x | ProSto.Appendices.sourceProbabilityMass ν' x≥ProSto.Appendices.sourceProbabilityMass μ' x}
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hh := ProSto.Appendices.sourceTotalVariation_attained ν' μ'
  rw [hh]
  change |(ν' A).toReal-(μ' A).toReal|≤_
  rw [show ν' A=ν ((Subtype.val : C → E) ⁻¹' A) from Measure.map_apply measurable_subtype_coe hA,
    show μ' A=μ ((Subtype.val : C → E) ⁻¹' A) from Measure.map_apply measurable_subtype_coe hA]
  exact le_csSup hb ⟨(Subtype.val : C → E) ⁻¹' A,rfl⟩

end ProSto.Markov
