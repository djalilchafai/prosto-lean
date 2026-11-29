import ProSto.Basics.IidRealLILStepLawMoments
import ProSto.Martingales.IIDStrongLawReverseSourceTheorem

/-! Actual embedding-clock strong law and nonexplosion, from the derived
iid clock increments and their genuine finite mean equal to target variance.
Zero-duration steps are retained; positive variance forces the clock to infinity.
-/

open MeasureTheory ProbabilityTheory Filter ProSto.Brownian
open scoped NNReal ENNReal Topology BigOperators

noncomputable section
namespace ProSto.Basics

theorem iidRealLILArrayStep_clock_sum {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) (B : ℝ≥0 → Ω → ℝ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) (n : ℕ) :
    (∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).2) =
      ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ) := by
  induction n with
  | zero => simp [iidRealLILArrayTimes, iidRealLILEmbeddingTimes]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ) +
        (((iidRealLILArrayTimes Q G B (n+1) z).toNNReal : ℝ) -
          ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ)) = _
      ring

theorem iidRealLILArrayStep_spatial_sum {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) (B : ℝ≥0 → Ω → ℝ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) (n : ℕ) :
    (∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) =
      B (iidRealLILArrayTimes Q G B n z).toNNReal z.1 - B 0 z.1 := by
  induction n with
  | zero => simp [iidRealLILArrayTimes, iidRealLILEmbeddingTimes]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      change (B (iidRealLILArrayTimes Q G B n z).toNNReal z.1 - B 0 z.1) +
        (B (iidRealLILArrayTimes Q G B (n+1) z).toNNReal z.1 -
          B (iidRealLILArrayTimes Q G B n z).toNNReal z.1) = _
      ring

theorem iidRealLIL_clock_strong_law {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion,
      Tendsto (fun n => ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ) / n)
        atTop (𝓝 (Var[id; ν])) ∧
      Tendsto (fun n => ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ)) atTop atTop ∧
      Tendsto (fun n => iidRealLILArrayTimes Q G B n z) atTop (𝓝 ∞) ∧
      (⨆ n, iidRealLILArrayTimes Q G B n z) = ∞ := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  let Z : ℕ → NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P → ℝ :=
    fun n z => (iidRealLILArrayStep Q G B n z).2
  have hZi := iidRealLIL_array_clocks_iid Q G B hB hm
  have hMom := iidRealLIL_array_target_law_clock_mean Q B hB hm ν hL2 hc hv
  have hZm (n : ℕ) : Measurable (Z n) :=
    measurable_snd.comp (iidRealLIL_array_step_restricted_law Q G B hB hm n).1
  have hSLLN := (ProSto.Martingales.iidStrongLaw_reverse_source Z hZm hZi.1 hZi.2 (hMom 0).2.1).1
  have he : (∫ z, Z 0 z ∂P.completion) = Var[id; ν] := (hMom 0).2.2
  rw [he] at hSLLN
  filter_upwards [hSLLN, iidRealLILArrayTimes_finite Q G B hB hm] with z hz hf
  have hRatio : Tendsto (fun n => ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ) / n)
      atTop (𝓝 (Var[id; ν])) := by
    change Tendsto (fun n => (∑ k ∈ Finset.range n, Z k z) / (n : ℝ)) atTop (𝓝 (Var[id; ν])) at hz
    simpa only [Z, iidRealLILArrayStep_clock_sum] using hz
  have hReal : Tendsto (fun n => ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ)) atTop atTop := by
    have hh := hRatio.pos_mul_atTop hv tendsto_natCast_atTop_atTop
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact div_mul_cancel₀ _ hn0
  have hTop : Tendsto (fun n => iidRealLILArrayTimes Q G B n z) atTop (𝓝 ∞) := by
    have hh := ENNReal.tendsto_ofReal_nhds_top.mpr hReal
    convert hh using 1
    funext n
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (hf n).ne]
  exact ⟨hRatio, hReal, hTop, tendsto_nhds_unique
    (tendsto_atTop_iSup (iidRealLILArrayTimes_monotone Q G B z)) hTop⟩

end ProSto.Basics
