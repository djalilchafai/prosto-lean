import ProSto.Martingales.ContinuousLocalCompactInputPaths
import ProSto.Brownian.WienerIntegralContinuousDoob

/-! A genuine ambient-measurable integrable square envelope on every compact
horizon for a continuous true L2 martingale. It is a chosen measurable path
lift; raw uncountable-supremum measurability or original-time adaptation of
the lift is not asserted. No uniform-in-time L2 bound or fourth moment is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 def continuousLocal_compactSquareEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) (ω : Ω) : ℝ :=
  ‖continuousLocal_compactInputPath P M hc T ω‖^2

 lemma continuousLocal_compactSquareEnvelope_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (M t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0) :
    Measurable (continuousLocal_compactSquareEnvelope P M hc T) :=
  (continuousLocal_compactInputPath_measurable P M hm hc T).norm.pow_const 2

 theorem continuousLocal_l2_compact_envelope {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) (T : ℝ≥0) :
    Integrable (continuousLocal_compactSquareEnvelope P M hc T) P ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, (M t ω)^2 ≤ continuousLocal_compactSquareEnvelope P M hc T ω := by
  let X := continuousLocal_compactInputPath P M hc T
  have hXm : Measurable X := continuousLocal_compactInputPath_measurable P M
    (fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable) hc T
  have hpath := continuousLocal_compactInputPath_ae P M hc T
  have hd := sourceWiener_continuous_doob P F M hM T X
    (fun t => hpath.mono (fun ω hω => hω t)) h2
  refine ⟨?_,?_⟩
  · refine ⟨hXm.aestronglyMeasurable.norm.pow 2,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun ω => sq_nonneg ‖X ω‖))).mpr ?_⟩
    exact lt_of_le_of_lt hd ENNReal.ofReal_lt_top
  · filter_upwards [hpath] with ω hω
    intro t ht
    let q : Icc (0 : ℝ≥0) T := ⟨t,bot_le,ht⟩
    have hh := (sq_le_sq₀ (norm_nonneg (X ω q)) (norm_nonneg (X ω))).mpr
      ((X ω).norm_coe_le_norm q)
    change (M t ω)^2 ≤ ‖X ω‖^2
    have hx : X ω q=M t ω := hω q
    simpa only [hx,Real.norm_eq_abs,sq_abs] using hh

end
end ProSto.Martingales
