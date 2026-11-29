import ProSto.Martingales.ContinuousLocalClockLevelGlobalMaximal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual all-time maximal tail estimates for derived clock-level stopped
martingales. Both measurability and the probability bound are consequences of
adaptation, continuity and finite energy, not input contracts. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousLocal_squaredSup_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {F : Filtration ℝ≥0 mΩ} (N : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted F N) (hc : ∀ ω, Continuous (fun t => N t ω)) :
    Measurable (fun ω => ⨆ t : ℝ≥0, ENNReal.ofReal ((N t ω)^2)) := by
  have he : (fun ω => ⨆ t : ℝ≥0, ENNReal.ofReal ((N t ω)^2))=
      (fun ω => ⨆ k : ℕ, ENNReal.ofReal ((N (TopologicalSpace.denseSeq ℝ≥0 k) ω)^2)) := by
    funext ω
    exact (continuousLocal_dense_squaredSup N hc ω).symm
  rw [he]
  exact Measurable.iSup (fun k => ENNReal.measurable_ofReal.comp
    (((ha _).mono (F.le _)).measurable.pow_const 2))

/-- The probability of any actual excursion after clock-level stopping is
controlled over all physical times, including an infinite time horizon. -/
theorem continuousLocal_clockLevel_maximal_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0)
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    let τ := brownianLevelHittingTime A ((n : ℝ)+1)
    P {ω | ∃ t : ℝ≥0, r ≤ |stoppedProcess M τ t ω|} ≤
      ENNReal.ofReal (4*((n : ℝ)+1))/ENNReal.ofReal (r^2) := by
  let τ := brownianLevelHittingTime A ((n : ℝ)+1)
  let N := stoppedProcess M τ
  let G : Ω → ℝ≥0∞ := fun ω => ⨆ t : ℝ≥0, ENNReal.ofReal ((N t ω)^2)
  have hN := continuousLocal_clockLevel_martingale hcomplete hA hcM hM0 hcA hA0 n
  have hG : Measurable G := continuousLocal_squaredSup_measurable N hN.stronglyAdapted
    (continuousLocal_raw_stopped_continuous M hcM τ)
  have hsub : {ω | ∃ t : ℝ≥0, r ≤ |N t ω|} ⊆ {ω | ENNReal.ofReal (r^2) ≤ G ω} := by
    rintro ω ⟨t,ht⟩
    exact (ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (N t ω),sq_abs (N t ω)])).trans
      (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal ((N t ω)^2)) t)
  calc
    _ ≤ P {ω | ENNReal.ofReal (r^2) ≤ G ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, G ω ∂P)/ENNReal.ofReal (r^2) := meas_ge_le_lintegral_div hG.aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr))) ENNReal.ofReal_ne_top
    _ ≤ _ := ENNReal.div_le_div_right
      (continuousLocal_clockLevel_global_maximal hcomplete hA hcM hM0 hcA hA0 n) _

end
end ProSto.Martingales
