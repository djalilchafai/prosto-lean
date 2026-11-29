import ProSto.Basics.IidRealLILArrayBetweenClock
import ProSto.Basics.IidRealLILClockStrongLaw
import ProSto.Basics.IidRealLILDeterministicTimeChange
import ProSto.Brownian.LLITimeInversion

/-! The LIL on the actual randomized-exit construction. Every clock,
excursion and Brownian premise of the deterministic time change is derived
on the constructed product space from the target law's finite variance. -/

open MeasureTheory ProbabilityTheory Filter ProSto.Brownian
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_array_lil {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion,
      liminf (fun n => (((∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) /
        iidRealLILWalkScale (Var[id; ν]) n : ℝ) : EReal)) atTop = -1 ∧
      limsup (fun n => (((∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) /
        iidRealLILWalkScale (Var[id; ν]) n : ℝ) : EReal)) atTop = 1 := by
  let G := iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)
  letI : IsProbabilityMeasure G := (iidRealLILIntervalMixture_centered_construction ν hL2 hc hv).2.1
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  let BP : ℝ≥0 → S → ℝ := fun t z => B t z.1
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  have hmBc (t : ℝ≥0) : Measurable (BP t) :=
    ((measurable_pi_apply (0 : Fin 1)).comp
      ((iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm 0).adapted t)).mono
        ((iidRealLILPrefixCompletedFiltration Q G B hm 0).le t) le_rfl
  have hlil := lli_large_time_standard P.completion BP hBc hmBc
  filter_upwards [iidRealLIL_clock_strong_law Q B hB hm ν hL2 hc hv,
    iidRealLIL_array_excursion_tail_control Q B hB hm ν hL2 hc hv,
    iidRealLIL_array_between_clock_bound Q G B hB hm,
    iidRealLILArrayTimes_finite Q G B hB hm,
    hlil, hBc.toIsPreBrownianReal.eval_zero_ae_eq_zero] with z hclock hexc hbetween hfin hlim hz
  let τ : ℕ → ℝ≥0 := fun n => (iidRealLILArrayTimes Q G B n z).toNNReal
  have h0 : τ 0 = 0 := by simp [τ, iidRealLILArrayTimes, iidRealLILEmbeddingTimes]
  have hmono : Monotone τ := fun i j hij => ENNReal.toNNReal_mono (hfin j).ne
    (iidRealLILArrayTimes_monotone Q G B z hij)
  have ht : Tendsto τ atTop atTop := NNReal.tendsto_coe_atTop.mp hclock.2.1
  have hb : ∀ n t, τ n ≤ t → t ≤ τ (n+1) →
      |B t z.1 - B (τ n) z.1| ≤ iidRealLILArrayExcursion Q G B hB hm n z :=
    fun n t hlo hhi => hbetween n t hlo hhi (hexc.1 n)
  have hh := iidRealLIL_deterministic_time_change (fun t => B t z.1) τ h0 hmono ht
    (Var[id; ν]) hv hclock.1 (fun n => iidRealLILArrayExcursion Q G B hB hm n z)
    hexc.2.1 hb hlim.1 hlim.2
  have hs (n : ℕ) : (∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) = B (τ n) z.1 := by
    rw [iidRealLILArrayStep_spatial_sum]
    change B (τ n) z.1 - BP 0 z = B (τ n) z.1
    exact (congrArg (fun r : ℝ => B (τ n) z.1 - r)
      (show BP 0 z = 0 from hz)).trans (sub_zero _)
  change liminf (fun n => (((∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) /
    iidRealLILWalkScale (Var[id; ν]) n : ℝ) : EReal)) atTop = -1 ∧
    limsup (fun n => (((∑ k ∈ Finset.range n, (iidRealLILArrayStep Q G B k z).1) /
    iidRealLILWalkScale (Var[id; ν]) n : ℝ) : EReal)) atTop = 1
  simpa only [hs] using hh

end ProSto.Basics
