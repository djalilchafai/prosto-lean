import ProSto.Basics.IidRealLILStoppedMartingale
import ProSto.Basics.IidRealLILIntervalExitRealClock
import ProSto.Basics.IidRealLILIntervalExitDuration
import ProSto.Basics.IidRealLILUniformDoob

/-! Uniform L2 control of the actual Brownian path stopped at its interval
exit. The second-moment bound is `a*b`, obtained from the actual clock mean;
Doob then bounds the countable excursion square by `4*a*b`.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_stopped_exit_L2 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    let F := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)
    let N := iidRealLILStoppedAt B (iidRealLILIntervalExit B a b)
    Martingale N F P ∧ (∀ t, MemLp (N t) 2 P) ∧
      (∀ t, (∫ ω, (N t ω)^2 ∂P) ≤ (a : ℝ) * b) := by
  let F := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)
  let T := iidRealLILIntervalExit B a b
  let N := iidRealLILStoppedAt B T
  have hF : BrownianCompleteFiltration P F := brownianNullAugmentedFiltration_complete _ _
  have hadapt (t : ℝ≥0) : Measurable[F t] (B t) :=
    (bmprop_natural_adapted B hm t).mono (brownianNullAugmentedFiltration_base_le _ _ t) le_rfl
  have hz : B 0 =ᵐ[P] fun _ => 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h0 : Integrable (B 0) P := (integrable_const (0 : ℝ)).congr hz.symm
  have hM : Martingale B F P := brownianNullAugmentedFiltration_martingale P _ B
    ((scalarBrownian_finOne_filtered hB hm).coordinate_martingale (0 : Fin 1) h0)
  have hT := iidRealLILIntervalExit_isStoppingTime P F hF B hadapt hB.cont a b
  have hN : Martingale N F P := iidRealLIL_stopped_martingale P F hF B hM hB.cont T hT
  have hbound (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖N t ω‖ ≤ (a : ℝ) + b := by
    filter_upwards [hB.cont, hz] with ω hc hzero
    have hf : min (T ω) (t : ℝ≥0∞) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have ht : (((min (T ω) (t : ℝ≥0∞)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T ω := by
      rw [ENNReal.coe_toNNReal hf]
      exact min_le_left _ _
    have hh := iidRealLILIntervalExit_bounds B a b ω hc hzero _ ht
    change ‖B (min (T ω) (t : ℝ≥0∞)).toNNReal ω‖ ≤ (a : ℝ) + b
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [a.property, b.property]
  refine ⟨hN, ?_, ?_⟩
  · intro t
    exact MemLp.of_bound (((hN.stronglyMeasurable t).mono (F.le t)).aestronglyMeasurable) _ (hbound t)
  · intro t
    have hclip := iidRealLILIntervalExitRealCutoff_clock_identity hB hm a b t
    have hfull := iidRealLILIntervalExit_duration hB hm a b
    have hle : (fun ω => ((iidRealLILIntervalExitRealCutoff B a b t ω).toNNReal : ℝ)) ≤ᵐ[P]
        fun ω => ((T ω).toNNReal : ℝ) := by
      filter_upwards [iidRealLILIntervalExit_finite_endpoints hB hm a b] with ω hω
      exact_mod_cast ENNReal.toNNReal_mono hω.1.ne (min_le_left (T ω) (t : ℝ≥0∞))
    calc
      _ = ∫ ω, ((iidRealLILIntervalExitRealCutoff B a b t ω).toNNReal : ℝ) ∂P := hclip.2.2.symm
      _ ≤ ∫ ω, ((T ω).toNNReal : ℝ) ∂P := integral_mono_ae hclip.1 hfull.1 hle
      _ = _ := hfull.2

theorem iidRealLIL_stopped_exit_excursion_square_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    (∫⁻ ω, ⨆ q : ℚ, ENNReal.ofReal
      ((iidRealLILStoppedAt B (iidRealLILIntervalExit B a b) (Real.toNNReal q) ω)^2) ∂P) ≤
        ENNReal.ofReal (4 * ((a : ℝ) * b)) := by
  have hh := iidRealLIL_stopped_exit_L2 P B hB hm a b
  exact iidRealLIL_uniform_countable_doob P _ _ hh.1 hh.2.1 _ hh.2.2 (fun q : ℚ => Real.toNNReal q)

end ProSto.Basics
