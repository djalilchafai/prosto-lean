import ProSto.Martingales.ContinuousLocalCompactEvaluationLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A derived fixed-time physical left limit agrees almost surely with the
actual compact completion. The primitive source construction supplies the
physical convergence; uniqueness in measure discharges the compact-version
identification used internally in the full strict-mesh proof. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_physicalLeft_compact_identification {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (J : ℕ) (T : ℝ≥0)
    (hT : T ≤ (J : ℝ≥0)) (R : Ω → ℝ)
    (hlim : Tendsto (fun n => eLpNorm (continuousLocal_globalDyadicLeft M n T-R) 2 P) atTop (𝓝 0)) :
    R =ᵐ[P] fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc J :
      Ω → C(Icc (0 : ℝ≥0) (J : ℝ≥0),ℝ)) ω ⟨T,⟨bot_le,hT⟩⟩ := by
  let Z : Ω → ℝ := fun ω => (continuousLocal_compactLeftLimit hM K hK hbM hc J :
    Ω → C(Icc (0 : ℝ≥0) (J : ℝ≥0),ℝ)) ω ⟨T,⟨bot_le,hT⟩⟩
  obtain ⟨hZ2,hZlim⟩ := continuousLocal_physicalLeft_fixedTime_L2_limit hM K hK hbM hc J
    ⟨T,⟨bot_le,hT⟩⟩ Z EventuallyEq.rfl
  have hRlim : Tendsto (fun n => eLpNorm (continuousLocal_physicalLeftProcess M J n T-R) 2 P)
      atTop (𝓝 0) := by
    have he (n : ℕ) := continuousLocal_globalDyadicLeft_on_horizon M n J T hT
    simpa only [he] using hlim
  exact tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hRlim)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hZlim)

end
end ProSto.Martingales
