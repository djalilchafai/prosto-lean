import ProSto.Martingales.ContinuousLocalL2GridEnergy

/-! The genuine initial-value L2 multiplier martingale. Hölder
integrability and conditional pull-out replace any boundedness or initial-
value independence assumption; no fourth moment is required. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_l2_initial_product_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) (h2 : ∀ t, MemLp (M t) 2 P) :
    Martingale (fun t ω => M 0 ω*(M t ω-M 0 ω)) F P := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => M t ω-M 0 ω
  have h0 := martingale_const_fun F P (hM.stronglyMeasurable 0) (hM.integrable 0)
  have hX : Martingale X F P := hM.sub h0
  have hi (t : ℝ≥0) : Integrable (fun ω => M 0 ω*X t ω) P :=
    (h2 0).integrable_mul ((h2 t).sub (h2 0))
  refine ⟨fun t => ((hM.stronglyMeasurable 0).mono (F.mono bot_le)).mul (hX.stronglyMeasurable t),?_⟩
  intro s t hst
  have hp := condExp_mul_of_stronglyMeasurable_left
    ((hM.stronglyMeasurable 0).mono (F.mono (show (0 : ℝ≥0) ≤ s from bot_le)))
    (hi t) (hX.integrable t)
  filter_upwards [hp,hX.condExp_ae_eq hst] with ω hpω hxω
  change P[(fun ω => M 0 ω*X t ω) | F s] ω=M 0 ω*X s ω
  exact hpω.trans (congrArg (fun x : ℝ => M 0 ω*x) hxω)

end
end ProSto.Martingales
