import ProSto.Martingales.ContinuousLocalStrictPastDyadic
import Mathlib.Probability.Process.Predictable

/-! Actual strict-past samples are predictable on an arbitrary original
filtration. Predictable measurability follows from the literal (a,b] × F_a
rectangles and the time-zero section; no completeness assumption is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_strictPastStep {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t=0 then M 0 ω else M (continuousLocal_physicalDyadicTime n (continuousLocal_strictPastCell n t)) ω

 lemma continuousLocal_strictPastStep_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) :
    continuousLocal_strictPastStep M n 0 ω=M 0 ω := by simp [continuousLocal_strictPastStep]

 theorem continuousLocal_strictPastStep_predictable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hm : StronglyAdapted F M) (n : ℕ) :
    IsStronglyPredictable F (continuousLocal_strictPastStep M n) := by
  classical
  have hpre (U : Set ℝ) (hU : IsOpen U) :
      MeasurableSet[F.predictable] (Function.uncurry (continuousLocal_strictPastStep M n) ⁻¹' U) := by
    have he : (Function.uncurry (continuousLocal_strictPastStep M n) ⁻¹' U)=
        ({0} ×ˢ {ω | M 0 ω ∈ U}) ∪ ⋃ i : ℕ,
          Ioc (continuousLocal_physicalDyadicTime n i) (continuousLocal_physicalDyadicTime n (i+1)) ×ˢ
            {ω | M (continuousLocal_physicalDyadicTime n i) ω ∈ U} := by
      ext ⟨t,ω⟩
      simp only [Set.mem_preimage,Function.uncurry_apply_pair,Set.mem_union,Set.mem_prod,
        Set.mem_singleton_iff,Set.mem_iUnion,Set.mem_Ioc,mem_ofPred_eq]
      by_cases ht : t=0
      · subst t
        simp [continuousLocal_strictPastStep]
      · have hpos : 0<t := pos_iff_ne_zero.mpr ht
        have hlo := continuousLocal_strictPastCell_lower n t hpos
        have hup := continuousLocal_strictPastCell_upper n t
        constructor
        · intro hω
          right
          refine ⟨continuousLocal_strictPastCell n t,⟨hlo,hup⟩,?_⟩
          simpa only [continuousLocal_strictPastStep,ite_eq_right ht] using hω
        · intro hω
          rcases hω with ⟨ht0,_⟩ | ⟨i,hi,hω⟩
          · exact False.elim (ht ht0)
          · have hc := continuousLocal_strictPastCell_eq_of_mem n t i hi
            simpa only [continuousLocal_strictPastStep,ite_eq_right ht,hc] using hω
    rw [he]
    apply MeasurableSet.union
    · exact measurableSet_predictable_singleton_bot_prod ((hm 0).measurable hU.measurableSet)
    · apply MeasurableSet.iUnion
      intro i
      exact measurableSet_predictable_Ioc_prod _ _ ((hm _).measurable hU.measurableSet)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (measurable_of_isOpen hpre).stronglyMeasurable

end
end ProSto.Martingales
