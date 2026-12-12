import ProSto.Martingales.ContinuousLocalCompactLeftLift

/-! Ambient measurable continuous lifts of the actual input paths on every
compact physical horizon. No original-filtration raw adaptation is claimed
for the lift; actual fixed-time processes remain unchanged almost surely. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_compactInputPath {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℝ≥0) (ω : Ω) : C(Icc (0 : ℝ≥0) T,ℝ) := by
  classical
  exact if hω : ω ∈ continuousLocal_continuityBadSet P M hc then 0 else
    ⟨fun t => M t ω,(continuousLocal_good_continuous P M hc ω hω).comp continuous_subtypeVal⟩

lemma continuousLocal_compactInputPath_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) T,
      continuousLocal_compactInputPath P M hc T ω t=M t ω := by
  have hne : ∀ᵐ ω ∂P, ω ∉ continuousLocal_continuityBadSet P M hc := by
    apply ae_iff.mpr
    simpa using continuousLocal_continuityBadSet_null P M hc
  filter_upwards [hne] with ω hω
  intro t
  simp only [continuousLocal_compactInputPath,dite_eq_right hω]
  rfl

lemma continuousLocal_compactInputPath_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    Measurable (continuousLocal_compactInputPath P M hc T) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  have he : (fun ω => continuousLocal_compactInputPath P M hc T ω t)=
      (fun ω => if ω ∈ continuousLocal_continuityBadSet P M hc then 0 else M t ω) := by
    funext ω
    by_cases hω : ω ∈ continuousLocal_continuityBadSet P M hc <;>
      simp [continuousLocal_compactInputPath,hω] <;> rfl
  rw [he]
  exact measurable_const.ite (continuousLocal_continuityBadSet_measurable P M hc) (hm t)

end
end ProSto.Martingales
