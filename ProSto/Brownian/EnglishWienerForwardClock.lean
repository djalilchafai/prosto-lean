import ProSto.Brownian.SourceWienerQuadraticBracket

/-! English D35. A delayed deterministic integrand refutes the printed
forward composition with the bracket, already at the single time one. -/
open MeasureTheory ProbabilityTheory ProSto.Martingales Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian
universe v

theorem english_wiener_forward_clock_counterexample {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    let f := sourceWienerInterval 1 2
    let A := sourceWienerEnergyClock f
    let F := sourceWienerIntegralFiltration B hm
    A 1 = 0 ∧ Tendsto (fun t => (A t:ℝ)) atTop (𝓝 1) ∧
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M F P ∧ (∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      IsSourceContinuousBracket F P M (fun t _ => (A t:ℝ)) ∧
      variance (M (A 1)) P = 0 ∧ ∀ {Ξ : Type v} [MeasurableSpace Ξ] (Q : Measure Ξ) (W : ℝ≥0 → Ξ → ℝ),
        IsBrownianReal W Q → variance (W (min 1 1)) Q = 1 ∧ ¬ IdentDistrib (M (A 1)) (W (min 1 1)) P Q := by
  let f := sourceWienerInterval 1 2
  let A := sourceWienerEnergyClock f
  have hf : f = sourceWienerTimeVector 2 - sourceWienerTimeVector 1 := sourceWienerInterval_eq_time_sub (by norm_num)
  have hp₀ : sourceWienerPast 0 f = 0 := by
    rw [hf,map_sub,sourceWienerPast_time,sourceWienerPast_time]
    norm_num
  have hp₁ : sourceWienerPast 1 f = 0 := by
    rw [hf,map_sub,sourceWienerPast_time,sourceWienerPast_time]
    norm_num
  have hA : A 1 = 0 := by
    have h := source_wiener_past_gram f 1 1
    rw [hp₁,min_self,inner_zero_left] at h
    exact Subtype.ext h.symm
  have hen : ‖f‖^2 = 1 := by
    rw [hf,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [sourceWienerTimeVector_inner]
    norm_num
  obtain ⟨_,_,hlim,M,hM,he,hbr,_,_⟩ := source_wiener_bracket_time_change P B hB hm f
  have hM0 : M (A 1) =ᵐ[P] 0 := by
    rw [hA]
    apply (he 0).trans
    change (sourceWienerIntegral P B hB (sourceWienerPast 0 f) : Ω → ℝ) =ᵐ[P] 0
    rw [hp₀,map_zero]
    exact Lp.coeFn_zero _ _ _
  have hz := (variance_congr hM0).trans (variance_zero P)
  refine ⟨hA,hen ▸ hlim,M,hM,he,hbr,hz,?_⟩
  intro Ξ mΞ Q W hW
  have hvar : variance (W (min 1 1)) Q = 1 := by
    rw [min_self, ← covariance_self (hW.toIsPreBrownianReal.aemeasurable 1),hW.toIsPreBrownianReal.covariance_eval]
    norm_num
  exact ⟨hvar, fun heq => by linarith [heq.variance_eq]⟩

end ProSto.Brownian
