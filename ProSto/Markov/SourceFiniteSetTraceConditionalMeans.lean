import ProSto.Markov.FiniteSetOriginalReturnExpectation

/-! Stopped-past excursion means and the attained finite-set bound in the return criterion. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem trace_endpoint_integral (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (F : Set E) (hmean : ∀ y ∈ F, canonicalMeanPositiveSetHit K hK F y < ⊤)
    (x : F) (k : ℕ) (A : Set (ℕ → E))
    (hA : MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace] A)
    (y : F) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let B := A ∩ {w | actualFiniteSetTraceInF F x w k = y}
    (∫⁻ w in B, actualFiniteSetExcursionDuration F x k w ∂P) =
      canonicalMeanPositiveSetHit K hK F y * P B := by
  intro P B
  let S := finiteSetCanonicalSourceProcess K hK x
  let T := actualSuccessiveSetReturnTime F k
  have hT : IsStoppingTime (sourceMarkovProcessFiltration S) T :=
    actualSuccessiveSetReturnTime_isStoppingTime F k
  let H := generalPathStoppedAtEndpoint S.trajectory T A y.val
  have hH : MeasurableSet H := hT.measurableSpace_le _
    (measurableSet_generalPathStoppedAtEndpoint S.trajectory
      (sourceMarkovProcess_coordinate_measurable S) T hT A hA y)
  have he : B =ᵐ[P] H := by
    filter_upwards [canonical_successiveSetReturns_finite_ae K hK F hmean x] with w hw
    obtain ⟨t,ht,htF⟩ := hw k
    have ht' : T w = (t : WithTop ℕ) := by simp [T,actualSuccessiveSetReturnTime,ht]
    change (w ∈ A ∧ actualFiniteSetTraceInF F x w k = y) =
      (w ∈ A ∧ w ∈ ⋃ u : ℕ, {z | T z = (u : WithTop ℕ) ∧ z u = y.val})
    simp only [actualFiniteSetTraceInF_of_finite F x w k t ht htF, Set.mem_iUnion,
      Set.mem_setOf_eq,ht',Subtype.ext_iff]
    apply propext
    constructor
    · rintro ⟨ha,hy⟩
      exact ⟨ha,t,rfl,hy⟩
    · rintro ⟨ha,u,hu,hy⟩
      have htu : t = u := WithTop.coe_injective hu
      exact ⟨ha,(congrArg w htu).trans hy⟩
  rw [Measure.restrict_congr_set he, measure_congr he,mul_comm]
  calc
    _ = ∫⁻ w in H, returnTimeCount (actualFirstPositiveSetHit F) (sourceMarkovStoppedShift S T y.val w)
        ∂S.measure := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hH] with w hw
      obtain ⟨t,ht,_⟩ := Set.mem_iUnion.mp hw.2
      have eqShift : constructCmRandomTimeShift T x.val w = sourceMarkovStoppedShift S T y.val w := by
        funext i
        simp [constructCmRandomTimeShift,sourceMarkovStoppedShift,generalPathRandomTimeShift,
          S,finiteSetCanonicalSourceProcess,ht]
      exact congrArg (returnTimeCount (actualFirstPositiveSetHit F)) eqShift
    _ = _ := sourceMarkov_positiveSetExcursion_integral S T hT A hA y F

/-- The numerator identities include null events. Ordinary event-conditional means
are recovered by division on precisely the events of positive probability. -/
theorem finite_set_trace_conditional_excursion_mean (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (F : Set E)
    (hmean : ∀ y ∈ F, canonicalMeanPositiveSetHit K hK F y < ⊤) (x y : F) (k : ℕ) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let A := {w | beforeReturnTime (actualFiniteSetTraceFirstReturn F x) k w}
    let B := {w | actualFiniteSetTraceInF F x w k = y}
    let U := actualFiniteSetExcursionDuration F x k
    let m := canonicalMeanPositiveSetHit K hK F y
    MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace] A ∧
    (∫⁻ w in A ∩ B, U w ∂P) = m * P (A ∩ B) ∧ (∫⁻ w in B, U w ∂P) = m * P B ∧
    (P B ≠ 0 → (∫⁻ w in B, U w ∂P) / P B = m ∧
      (∫⁻ w in A ∩ B, U w ∂P) = ((∫⁻ w in B, U w ∂P) / P B) * P (A ∩ B)) ∧
    (P (A ∩ B) ≠ 0 → (∫⁻ w in A ∩ B, U w ∂P) / P (A ∩ B) = (∫⁻ w in B, U w ∂P) / P B ∧
      (∫⁻ w in A ∩ B, U w ∂P) = ((∫⁻ w in A ∩ B, U w ∂P) / P (A ∩ B)) * P (A ∩ B)) := by
  intro P A B U m
  let _ : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
  have hA := traceBeforeReturn_stopped_measurable F x k
  have hab := trace_endpoint_integral K hK F hmean x k A hA y
  have hb : (∫⁻ w in B, U w ∂P) = m * P B := by
    simpa only [Set.univ_inter] using
      trace_endpoint_integral K hK F hmean x k Set.univ MeasurableSet.univ y
  refine ⟨hA,hab,hb,?_,?_⟩
  · intro hp
    have hratio : (∫⁻ w in B, U w ∂P) / P B = m := by
      rw [hb,ENNReal.mul_div_cancel_right hp (measure_ne_top _ _)]
    exact ⟨hratio,hratio ▸ hab⟩
  · intro hp
    have hpos : P B ≠ 0 := ne_bot_of_le_ne_bot hp (measure_mono Set.inter_subset_right)
    rw [hab,hb,ENNReal.mul_div_cancel_right hp (measure_ne_top _ _),
      ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]
    exact ⟨rfl,rfl⟩

/-- The source coefficient is the actual maximum attained by some member of F. -/
theorem finite_set_trace_attained_maximum_bound [DecidableEq E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ a b : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n a b)
    (F : Set E) (hF : F.Finite) (x : F)
    (hmean : ∀ y ∈ F, canonicalMeanPositiveSetHit K hK F y < ⊤) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let m := fun y : F => canonicalMeanPositiveSetHit K hK F y
    let q := ∑' k, P {w | beforeReturnTime (actualFiniteSetTraceFirstReturn F x) k w}
    ∃ b : F, (∀ y, m y ≤ m b) ∧
      canonicalMeanReturnTime K hK x ≤ m b * q ∧
      m b * q = m b * actualFiniteSetTraceMeanReturn K hK F x ∧
      m b * actualFiniteSetTraceMeanReturn K hK F x < ⊤ := by
  classical
  intro P m q
  letI := hF.fintype
  letI : Nonempty F := ⟨x⟩
  obtain ⟨b,_,hmax⟩ := Finset.univ.exists_max_image m Finset.univ_nonempty
  have hdom (y : F) := hmax y (Finset.mem_univ y)
  have hsum : q = actualFiniteSetTraceMeanReturn K hK F x :=
    (actualFiniteSetTraceMeanReturn_eq_survival_sum K hK F x).symm
  refine ⟨b,hdom,?_,congrArg (fun a => m b * a) hsum, ENNReal.mul_lt_top (hmean b b.prop)
    (actualFiniteSetTraceMeanReturn_lt_top K hK hirr F hF hmean x)⟩
  rw [hsum]
  exact canonicalMeanReturnTime_le_traceMeanReturn K hK hirr F hF hmean x (m b)
    (fun y hy => hdom ⟨y,hy⟩)

end ProSto.Markov
