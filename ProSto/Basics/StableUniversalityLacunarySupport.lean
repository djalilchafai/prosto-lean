import ProSto.Basics.StableUniversalityLacunaryPrefixIntegral

/-! Actual support, interval-event and atom calculations for the primitive law. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

lemma stableUniversalityPosition_nonneg (n : ℕ) : 0 ≤ stableUniversalityPosition n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact (stableUniversalityAtom_pos k).le

lemma stableUniversalityPosition_strictMono : StrictMono stableUniversalityPosition := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact stableUniversalityAtom_pos 0
  | succ k => exact stableUniversalityAtom_strictMono (Nat.lt_succ_self k)

lemma stableUniversalityPositiveLaw_nonneg : ∀ᵐ x ∂stableUniversalityPositiveLaw, 0≤x := by
  rw [ae_iff]
  change stableUniversalityPositiveLaw {x : ℝ | ¬0≤x}=0
  rw [stableUniversalityPositiveLaw,Measure.sum_apply _ (by measurability)]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  simp [Measure.smul_apply,Measure.dirac_apply',stableUniversalityPosition_nonneg]

lemma stableUniversalityPositiveLaw_singleton (k : ℕ) :
    stableUniversalityPositiveLaw {stableUniversalityAtom k}=ENNReal.ofReal (stableUniversalityWeight k) := by
  rw [stableUniversalityPositiveLaw,Measure.sum_apply _ (measurableSet_singleton _),tsum_eq_single (k+1)]
  · simp [Measure.smul_apply,Measure.dirac_apply',stableUniversalityPosition,stableUniversalityMass]
  · intro n hn
    have hne : stableUniversalityPosition n≠stableUniversalityAtom k := by
      intro he
      have hh : stableUniversalityPosition n=stableUniversalityPosition (k+1) := he
      exact hn (stableUniversalityPosition_strictMono.injective hh)
    simp [Measure.smul_apply,Measure.dirac_apply',hne]

lemma stableUniversalityPositiveLaw_negative_singleton (k : ℕ) :
    stableUniversalityPositiveLaw {-stableUniversalityAtom k}=0 := by
  apply measure_mono_null (t := {x : ℝ | ¬0≤x}) _
    ((ae_iff.mp stableUniversalityPositiveLaw_nonneg))
  intro x hx
  rcases hx with rfl
  change ¬0≤ -stableUniversalityAtom k
  linarith [stableUniversalityAtom_pos k]

lemma stableUniversality_even_integral (f : ℝ → ℝ)
    (hm : Measurable f) (hi : Integrable f stableUniversalityPositiveLaw) (he : ∀ x, f (-x)=f x) :
    (∫ x, f x ∂stableUniversalityLacunaryLaw)=(∫ x, f x ∂stableUniversalityPositiveLaw) := by
  have hn : Integrable f (stableUniversalityPositiveLaw.map (fun x : ℝ => -x)) := by
    apply (integrable_map_measure hm.aestronglyMeasurable (by fun_prop)).mpr
    simpa only [Function.comp_def,he] using hi
  rw [stableUniversalityLacunaryLaw,integral_add_measure hi.smul_measure_nnreal hn.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  simp only [he,NNReal.smul_def,smul_eq_mul]
  change (1/2 : ℝ)* (∫ x, f x ∂stableUniversalityPositiveLaw)+
    (1/2 : ℝ)* (∫ x, f x ∂stableUniversalityPositiveLaw)=(∫ x, f x ∂stableUniversalityPositiveLaw)
  ring

lemma stableUniversalityLacunaryLaw_positive_atom (k : ℕ) :
    stableUniversalityLacunaryLaw.real {stableUniversalityAtom k}=stableUniversalityWeight k/2 := by
  rw [stableUniversalityLacunaryLaw,measureReal_add_apply,measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply]
  have hn : stableUniversalityPositiveLaw.map (fun x : ℝ => -x) {stableUniversalityAtom k}=0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have he : (fun x : ℝ => -x) ⁻¹' {stableUniversalityAtom k}={-stableUniversalityAtom k} := by
      ext x
      simp
    rw [he,stableUniversalityPositiveLaw_negative_singleton]
  simp only [measureReal_def,stableUniversalityPositiveLaw_singleton,hn,ENNReal.toReal_zero,
    ENNReal.toReal_ofReal (stableUniversalityWeight_nonneg k),mul_zero,add_zero]
  norm_num
  ring

end ProSto.Basics
