import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Law equality and eventual equality transport for actual source random
variables. These are measure identities, not convergence premises at endpoints. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Markov
variable {Ω Ξ Ξ' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Ξ']

theorem sourceDistribution_eventually_ae_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (X Y : ℕ → Ω → ℝ) (Z : Ξ → ℝ)
    (hX : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (hY : ∀ n,AEMeasurable (Y n) P) (he : ∀ᶠ n in atTop,X n=ᵐ[P] Y n) :
    TendstoInDistribution Y atTop Z (fun _ => P) Q where
  forall_aemeasurable := hY
  aemeasurable_limit := hX.aemeasurable_limit
  tendsto := by
    apply hX.tendsto.congr'
    filter_upwards [he] with n hn
    exact Subtype.ext (Measure.map_congr hn)

theorem sourceDistribution_retarget_law (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ξ) [IsProbabilityMeasure Q] (R : Measure Ξ') [IsProbabilityMeasure R]
    (X : ℕ → Ω → ℝ) (Z : Ξ → ℝ) (W : Ξ' → ℝ)
    (hX : TendstoInDistribution X atTop Z (fun _ => P) Q)
    (hW : AEMeasurable W R) (hlaw : Measure.map Z Q=Measure.map W R) :
    TendstoInDistribution X atTop W (fun _ => P) R where
  forall_aemeasurable := hX.forall_aemeasurable
  aemeasurable_limit := hW
  tendsto := by
    have hh : (⟨Measure.map Z Q,inferInstance⟩ : ProbabilityMeasure ℝ)=⟨Measure.map W R,inferInstance⟩ := Subtype.ext hlaw
    rw [← hh]
    exact hX.tendsto

end ProSto.Markov
