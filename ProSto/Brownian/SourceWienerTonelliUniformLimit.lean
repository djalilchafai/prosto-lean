import ProSto.Brownian.SourceWienerStepPathEstimates
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Tonelli summability and uniform convergence of the full fast sequence
of continuous step integrals on the original probability space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_step_tonelli_limit (T : ℝ≥0) (f : SourceWienerHilbert)
    (a : ℕ → SourceWienerStepCoefficients)
    (ha : ∀ n, ‖sourceWienerStepIntegrand (a n)-f‖ ≤ (1/2 : ℝ)^n) :
    let Z := fun n => sourceWienerCompactStep P B hB hm T (a n)
    let L := sourceWienerCompactModification P B hB hm f T
    (∫⁻ ω, ∑' n, ‖Z n ω - Z (n+1) ω‖ₑ ∂P) < ∞ ∧
    (∀ᵐ ω ∂P, Summable (fun n => ‖Z n ω - Z (n+1) ω‖) ∧ CauchySeq (fun n => Z n ω) ∧
      Tendsto (fun n => Z n ω) atTop (𝓝 (L ω))) ∧
    ∀ (t : Icc (0 : ℝ≥0) T) (Y : Ω → ℝ),
      TendstoInMeasure P (fun n ω => Z n ω t) atTop Y →
        Y =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f) := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let Z := fun n => sourceWienerCompactStep P B hB hm T (a n)
  let L := sourceWienerCompactModification P B hB hm f T
  let D := fun n ω => Z n ω - Z (n+1) ω
  let d := fun n => a n - a (n+1)
  have he (n) : D n = sourceWienerCompactStep P B hB hm T (d n) := funext fun ω =>
    (source_wiener_compact_step_sub P B hB hm T _ _ ω).symm
  have h2 (n) : MemLp (D n) 2 P := he n ▸ sourceWienerCompactStep_memLp P B hB hm T _
  have hnat (n) : ‖sourceWienerStepIntegrand (d n)‖ ≤ 2 * (1/2:ℝ)^n := by
    dsimp only [d]
    rw [map_sub]
    calc
      _ ≤ ‖sourceWienerStepIntegrand (a n) - f‖ + ‖sourceWienerStepIntegrand (a (n+1))-f‖ := by
        simpa only [← dist_eq_norm, dist_comm f] using dist_triangle (sourceWienerStepIntegrand (a n)) f
          (sourceWienerStepIntegrand (a (n+1)))
      _ ≤ _ := by nlinarith [ha n, ha (n+1), pow_succ (1/2:ℝ) n, pow_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) n]
  have hbound (n) : eLpNorm (D n) 2 P ≤ ENNReal.ofReal (4 * (1/2:ℝ)^n) := by
    rw [he n, ← Lp.enorm_toLp (sourceWienerCompactStep_memLp P B hB hm T (d n)), ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((sourceWienerCompactStepLp_norm_le P B hB hm T (d n)).trans
      (by linarith [hnat n]))
  have hfinite : ∑' n, eLpNorm (D n) 2 P < ∞ := lt_of_le_of_lt
    (ENNReal.tsum_le_tsum hbound) (((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).mul_left 4).tsum_ofReal_lt_top)
  have hext : (∫⁻ ω, ∑' n, ‖D n ω‖ₑ ∂P) < ∞ := by
    rw [lintegral_tsum (fun n => (h2 n).aestronglyMeasurable.enorm)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun n => ?_)) hfinite
    rw [← eLpNorm_one_eq_lintegral_enorm (h2 n).aestronglyMeasurable]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hsum := summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1:ℝ≥0∞) ≤ 2) hfinite.ne
  have hconv : Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n => norm_nonneg _) ha (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hlp := sourceWienerCompactIntegral_step_tendsto P B hB hm T f a hconv
  obtain ⟨k,hk, hklim⟩ := (tendstoInMeasure_of_tendsto_Lp hlp).exists_seq_tendsto_ae
  have hrep (n) : (sourceWienerCompactStepLp P B hB hm T (a n) : Ω → _) =ᵐ[P] Z n :=
    (sourceWienerCompactStep_memLp P B hB hm T (a n)).coeFn_toLp
  have hpath : ∀ᵐ ω ∂P, Summable (fun n => ‖D n ω‖) ∧ CauchySeq (fun n => Z n ω) ∧
      Tendsto (fun n => Z n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hsum, hklim, ae_all_iff.mpr hrep] with ω hs hl heω
    have hc : CauchySeq (fun n => Z n ω) := cauchySeq_of_summable_dist (by simpa only [dist_eq_norm] using hs)
    refine ⟨hs,hc,tendsto_nhds_of_cauchySeq_of_subseq hc hk.tendsto_atTop ?_⟩
    exact hl.congr' (Eventually.of_forall (fun n => heω (k n)))
  refine ⟨hext,hpath,?_⟩
  intro t Y hY
  have hsec : TendstoInMeasure P (fun n ω => Z n ω t) atTop (fun ω => L ω t) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => ((ContinuousMap.measurable_eval t).comp (sourceWienerCompactStep_measurable P B hB hm T _)).aestronglyMeasurable)
      (hpath.mono fun ω hω => (ContinuousMap.evalCLM ℝ t : C(Icc (0 : ℝ≥0) T,ℝ) →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp hω.2.2)
  exact (tendstoInMeasure_ae_unique hY hsec).trans (sourceWienerCompactModification_ae P B hB hm f T t)

end ProSto.Brownian
