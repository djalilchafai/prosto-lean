import ProSto.Basics.IidRealLILIntervalExit
import ProSto.Brownian.ContinuousBoundedStoppingDyadic
import ProSto.Brownian.BrownianScalarExponentialMartingale
import ProSto.Brownian.BrownianNullAugmentedFiltration
import ProSto.Brownian.BmdmFullSourceTheorem

/-! Mean zero at the actual two-sided exit, derived by bounded optional
stopping and dominated convergence. The auxiliary completed Brownian space
will be constructed in the embedding; no completeness premise is intended
for the final iid theorem on the original probability space.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILIntervalExit_terminal_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [P.IsComplete]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (a b : ℝ≥0) :
    Integrable (fun ω => B (iidRealLILIntervalExit B a b ω).toNNReal ω) P ∧
      (∫ ω, B (iidRealLILIntervalExit B a b ω).toNNReal ω ∂P) = 0 := by
  let F := scalarBrownianNaturalFiltration B hm
  let G := brownianNullAugmentedFiltration P F
  let T := iidRealLILIntervalExit B a b
  have hz : B 0 =ᵐ[P] fun _ => 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h0 : Integrable (B 0) P := (integrable_const (0 : ℝ)).congr hz.symm
  have hbase : Martingale B F P :=
    (scalarBrownian_finOne_filtered hB hm).coordinate_martingale (0 : Fin 1) h0
  have hM : Martingale B G P := brownianNullAugmentedFiltration_martingale P F B hbase
  have hT : IsStoppingTime G T := iidRealLILIntervalExit_isStoppingTime P G
    (brownianNullAugmentedFiltration_complete P F) B
    (fun t => (bmprop_natural_adapted B hm t).mono
      (brownianNullAugmentedFiltration_base_le P F t) le_rfl) hB.cont a b
  let Tn (n : ℕ) : Ω → ℝ≥0∞ := fun ω => min (T ω) ((n : ℝ≥0) : ℝ≥0∞)
  have hnstop (n : ℕ) : IsStoppingTime G (Tn n) :=
    hT.min (isStoppingTime_const G (n : ℝ≥0))
  have hopt (n : ℕ) := continuousBoundedStopping_integral P G B hM hB.cont
    (Tn n) (hnstop n) (n : ℝ≥0) (fun _ => min_le_right _ _)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => B (Tn n ω).toNNReal ω) atTop
      (𝓝 (B (T ω).toNNReal ω)) := by
    filter_upwards [iidRealLILIntervalExit_finite_endpoints hB hm a b] with ω hω
    have hf : T ω ≠ ∞ := hω.1.ne
    obtain ⟨N, hN⟩ := exists_nat_ge ((T ω).toNNReal : ℝ)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hTn : T ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hf, ENNReal.coe_le_coe]
      exact_mod_cast hN.trans (show (N : ℝ) ≤ n from by exact_mod_cast hn)
    change B (T ω).toNNReal ω = B (min (T ω) ((n : ℝ≥0) : ℝ≥0∞)).toNNReal ω
    rw [min_eq_left hTn]
  have hbound (n : ℕ) : ∀ᵐ ω ∂P, ‖B (Tn n ω).toNNReal ω‖ ≤ (a : ℝ) + b := by
    filter_upwards [hB.cont, hz] with ω hc hzero
    have hf : Tn n ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    have ht : (((Tn n ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T ω := by
      rw [ENNReal.coe_toNNReal hf]
      exact min_le_left _ _
    have hb := iidRealLILIntervalExit_bounds B a b ω hc hzero _ ht
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [a.property, b.property]
  have hmeas : AEStronglyMeasurable (fun ω => B (T ω).toNNReal ω) P :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hopt n).1.aestronglyMeasurable) hlim
  have hboundT : ∀ᵐ ω ∂P, ‖B (T ω).toNNReal ω‖ ≤ (a : ℝ) + b := by
    filter_upwards [hB.cont, hz, iidRealLILIntervalExit_finite_endpoints hB hm a b]
      with ω hc hzero hf
    have ht : (((T ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ T ω :=
      (ENNReal.coe_toNNReal hf.1.ne).le
    have hb := iidRealLILIntervalExit_bounds B a b ω hc hzero _ ht
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [a.property, b.property]
  refine ⟨(integrable_const ((a : ℝ) + b)).mono' hmeas hboundT, ?_⟩
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : Ω => (a : ℝ) + b)
    (fun n => (hopt n).1.aestronglyMeasurable) (integrable_const _) hbound hlim
  have hval (n : ℕ) : (∫ ω, B (Tn n ω).toNNReal ω ∂P) = 0 := by
    rw [(hopt n).2, integral_congr_ae hz, integral_zero]
  exact tendsto_nhds_unique hconv (by simpa only [hval] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))

end ProSto.Basics
