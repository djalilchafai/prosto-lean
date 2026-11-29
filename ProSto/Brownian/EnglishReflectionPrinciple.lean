import ProSto.Brownian.EnglishReflectionHittingDensity
import ProSto.Brownian.SimpleWalkReflectionFullSourceTheorem

/-! Reflection of actual Brownian paths and a Gaussian-free formulation
in terms of the independent symmetric future at the hitting time. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- All three reflection conclusions on the original space, including time
zero. The supremum is almost surely measurable under the stated hypotheses. -/
theorem english_original_reflection_principle {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    (∀ a b : ℝ, 0 ≤ a → b ≤ a →
      (P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
        P {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a}) ∧
      (P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} = P {ω | 2*a-b ≤ B t ω})) ∧
    P.map (pathSupremum (B := B) t) = P.map (fun ω => |B t ω|) := by
  let := brownian_completion_isProbability P
  have hQ := brownian_completion_isBrownian P hB
  have hmQ := brownian_completion_eval_measurable P B hm
  refine ⟨fun a b ha hb => ⟨bmreflec_source_hitting_symmetry P.completion B hQ hmQ a b t,
    bmreflec_supremum_reflection P.completion B hQ hmQ a ha b hb t⟩, ?_⟩
  apply Measure.ext_of_Ici
  intro a
  rw [Measure.map_apply_of_aemeasurable (source_pathSupremum_aemeasurable P B hm hB.cont t)
    measurableSet_Ici, Measure.map_apply (hm t).abs measurableSet_Ici]
  exact (english_hit_cutoff_equalities P B hB hm a t).2.1

/-- Numeric values used in the reflection diagram, t=a=1 and b=3/4. -/
theorem english_reflection_figure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) :
    P {ω | (1:ℝ) ≤ pathSupremum (B := B) 1 ω ∧ B 1 ω ≤ 3/4} = P {ω | 5/4 ≤ B 1 ω} := by
  simpa only [show 2*(1:ℝ)-3/4 = 5/4 by norm_num] using
    ((english_original_reflection_principle P B hB hm 1).1 1 (3/4) (by norm_num) (by norm_num)).2

/-- General reflection step. The future path after the first hit is
independent of the hitting time and invariant in law under sign change.
Only these laws, continuity, and the attained level enter the proof. -/
theorem english_reflection_of_independent_symmetric_future {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ a) (t : ℝ≥0)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun r => B r ω)) (hzero : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hT : Measurable (brownianLevelHittingTime B a))
    (hhit : ∀ᵐ ω ∂P, B (brownianLevelHittingTime B a ω).toNNReal ω = a)
    (hY : AEMeasurable (scalarBrownianStoppedShift B (brownianLevelHittingTime B a)) P)
    (hI : IndepFun (brownianLevelHittingTime B a) (scalarBrownianStoppedShift B (brownianLevelHittingTime B a)) P)
    (hS : P.map (scalarBrownianStoppedShift B (brownianLevelHittingTime B a)) =
      P.map (fun ω r => -scalarBrownianStoppedShift B (brownianLevelHittingTime B a) ω r)) :
    P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} = P {ω | 2*a-b ≤ B t ω} := by
  let T := brownianLevelHittingTime B a
  let Y := scalarBrownianStoppedShift B T
  have hneg : Measurable (fun p : ℝ≥0 → ℝ => fun r => -p r) :=
    Measurable.of_eval (fun r => (measurable_pi_apply r).neg)
  have hn : AEMeasurable (fun ω r => -Y ω r) P := hneg.comp_aemeasurable hY
  have hI' : IndepFun T (fun ω r => -Y ω r) P := hI.comp measurable_id hneg
  have hj : P.map (fun ω => (T ω,Y ω)) = P.map (fun ω => (T ω,fun r => -Y ω r)) :=
    (IndepFun.map_prod_eq_prod_map_map hT.aemeasurable hY hI).trans
      ((congrArg (fun ν => (P.map T).prod ν) hS).trans
        (IndepFun.map_prod_eq_prod_map_map hT.aemeasurable hn hI').symm)
  have hc : ∀ᵐ ω ∂P, Continuous (Y ω) := by
    filter_upwards [hcont] with ω hω
    exact (continuous_apply 0).comp
      (sourceBrownianStoppedShift_continuous (fun r ω (_ : Fin 1) => B r ω) T ω
        (continuous_pi fun _ => hω))
  let u : ℝ≥0∞ → ℝ≥0 := fun z => t-z.toNNReal
  have hu : Measurable u := measurable_const.sub ENNReal.measurable_toNNReal
  have hX := brownian_random_path_evaluation_aemeasurable P T hT Y hY hc u hu
  have hZ := brownian_random_path_evaluation_aemeasurable P T hT _ hn
    (hc.mono fun _ h => h.neg) u hu
  have hs := brownian_random_path_evaluation_symmetry P T hT Y hY hc u hu hj
  let K : Set (ℝ≥0∞ × ℝ) := {p | p.1 ≤ t ∧ p.2 ≤ b-a}
  have hK : MeasurableSet K := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)
  have he := congrArg (fun ν : Measure (ℝ≥0∞ × ℝ) => ν K) hs
  rw [Measure.map_apply_of_aemeasurable hX hK, Measure.map_apply_of_aemeasurable hZ hK] at he
  refine (measure_congr ?_).trans (he.trans (measure_congr ?_))
  · filter_upwards [hcont,hzero,hhit] with ω hω h0 hh
    change (a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b) = (T ω ≤ t ∧ Y ω (u (T ω)) ≤ b-a)
    rw [← brownian_hit_le_iff_sup_of_zero B a ha ω t hω h0]
    apply propext
    by_cases ht : T ω ≤ (t:ℝ≥0∞)
    · have hv : Y ω (u (T ω)) = B t ω-a := (scalarBrownianStoppedShift_reconstruct B T ω t ht).trans (by rw [hh])
      change (T ω ≤ t ∧ B t ω ≤ b) ↔ _
      rw [hv]; constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1,by linarith⟩
    · exact iff_of_false (fun h => ht h.1) (fun h => ht h.1)
  · filter_upwards [hcont,hzero,hhit] with ω hω h0 hh
    change (T ω ≤ t ∧ -Y ω (u (T ω)) ≤ b-a) = (2*a-b ≤ B t ω)
    apply propext
    by_cases ht : T ω ≤ (t:ℝ≥0∞)
    · have hv : Y ω (u (T ω)) = B t ω-a := (scalarBrownianStoppedShift_reconstruct B T ω t ht).trans (by rw [hh])
      rw [hv]; constructor
      · rintro ⟨_,h⟩; linarith
      · intro h; exact ⟨ht,by linarith⟩
    · refine iff_of_false (fun h => ht h.1) (fun h => ht ?_)
      exact (brownian_hit_le_iff_sup_of_zero B a ha ω t hω h0).mpr
        ((show a ≤ B t ω by linarith).trans (brownian_eval_le_pathSupremum B ω t hω))

end ProSto.Brownian
