import ProSto.Martingales.ContinuousLocalRawStoppedLocal

/-! Stopping stability of the intrinsic compensated-square bracket interface.
This derives a bracket for the actually stopped process from an existing
intrinsic bracket; it does not assume or claim generic bracket existence. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_stopped_monotone {Ω : Type*} (A : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (ha : Monotone (fun t => A t ω)) :
    Monotone (fun t => stoppedProcess A τ t ω) := by
  cases hτω : τ ω with
  | top =>
    intro s t hst
    change stoppedProcess A τ s ω ≤ stoppedProcess A τ t ω
    rw [stoppedProcess_eq_of_le (show (s : WithTop ℝ≥0) ≤ τ ω by rw [hτω]; exact le_top),
      stoppedProcess_eq_of_le (show (t : WithTop ℝ≥0) ≤ τ ω by rw [hτω]; exact le_top)]
    exact ha hst
  | coe r =>
    intro s t hst
    change stoppedProcess A τ s ω ≤ stoppedProcess A τ t ω
    have he (u : ℝ≥0) : stoppedProcess A τ u ω=A (min u r) ω := by
      unfold stoppedProcess
      rw [hτω,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    rw [he s,he t]
    exact ha (min_le_min_right r hst)

/-- Actual stopping times preserve the intrinsic bracket pair for the raw
continuous auxiliary processes. Neither finite stopping times nor a new
compensated-square contract is supplied. -/
theorem continuousLocal_raw_stopped_intrinsicBracket {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω))
    (hcA : ∀ ω, Continuous (fun t => A t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    IsSourceContinuousBracket F P (stoppedProcess M τ) (stoppedProcess A τ) := by
  refine ⟨continuousLocal_raw_stopped_isLocal hA.local_martingale hcM τ hτ,
    hA.adapted.stoppedProcess hcA hτ,
    Eventually.of_forall (continuousLocal_raw_stopped_continuous A hcA τ),?_,?_,?_⟩
  · simpa only [continuousLocal_raw_stopped_zero A τ] using hA.zero_ae
  · filter_upwards [hA.monotone_ae] with ω hω
    exact continuousLocal_stopped_monotone A τ ω hω
  · have hc (ω : Ω) : Continuous (fun t => (M t ω-M 0 ω)^2-A t ω) :=
      ((hcM ω).sub continuous_const).pow 2 |>.sub (hcA ω)
    have hh := continuousLocal_raw_stopped_isLocal hA.compensated_local hc τ hτ
    convert hh using 1
    funext t ω
    rw [continuousLocal_raw_stopped_zero M τ]
    rfl

end
end ProSto.Martingales
