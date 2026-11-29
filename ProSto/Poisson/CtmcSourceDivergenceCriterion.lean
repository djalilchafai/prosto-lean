import ProSto.Poisson.CtmcSourceInfiniteTransform

/-! The displayed divergence probability and bounded-rate conclusion. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem sourceCtmc_reciprocal_tsum_ne_top_iff (rate : S → ℝ)
    (hr : ∀ s, 0 < rate s) (z : ℕ → S) :
    (∑' k, ENNReal.ofReal (1 / rate (z k))) ≠ ∞ ↔ Summable (fun k => 1 / rate (z k)) := by
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (le_of_lt (one_div_pos.mpr (hr _)))]
      using ENNReal.summable_toReal h
  · exact fun h => h.tsum_ofReal_ne_top

theorem sourceCtmc_divergence_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P) :
    P {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞} =
      P {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) = ∞} := by
  have ht : Measurable (nonExplosionTotalTime (sourceCtmcHolding Z A)) := by
    unfold nonExplosionTotalTime nonExplosionPartialTime
    exact Measurable.iSup (fun n => Finset.measurable_sum _
      (fun k _ => sourceCtmcHolding_measurable Z hZ A hA k))
  have hs : Measurable (fun ω => ∑' k, ENNReal.ofReal (1 / rate (Z k ω))) := by
    fun_prop
  have he := sourceCtmc_finite_probability P Z hZ A hA rate hr hlaw hiA hZA
  have hset : {ω | Summable (fun k => 1 / rate (Z k ω))} =
      {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) ≠ ∞} := by
    ext ω
    exact (sourceCtmc_reciprocal_tsum_ne_top_iff rate hr (fun k => Z k ω)).symm
  rw [hset] at he
  have ht' : MeasurableSet {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω ≠ ∞} :=
    ((measurableSet_singleton ∞).preimage ht).compl
  have hs' : MeasurableSet {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) ≠ ∞} :=
    ((measurableSet_singleton ∞).preimage hs).compl
  have hc := congrArg (fun a : ℝ≥0∞ => 1-a) he
  have htc := measure_compl ht' (measure_ne_top P _)
  have hsc := measure_compl hs' (measure_ne_top P _)
  simp only [measure_univ] at htc hsc
  simpa only [Set.compl_setOf, not_not] using htc.trans (hc.trans hsc.symm)

theorem sourceCtmc_nonexplosion_of_reciprocal_divergence
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (hd : ∀ᵐ ω ∂P, ¬ Summable (fun k => 1 / rate (Z k ω))) :
    ∀ᵐ ω ∂P, nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ := by
  rw [ae_iff] at hd ⊢
  simp only [not_not] at hd
  exact (sourceCtmc_finite_probability P Z hZ A hA rate hr hlaw hiA hZA).trans hd

theorem sourceCtmc_nonexplosion_of_bounded_rates (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (C : ℝ) (hC : 0 < C) (hb : ∀ s, rate s ≤ C) :
    ∀ᵐ ω ∂P, nonExplosionTotalTime (sourceCtmcHolding Z A) ω = ∞ := by
  apply sourceCtmc_nonexplosion_of_reciprocal_divergence P Z hZ A hA rate hr hlaw hiA hZA
  exact Filter.Eventually.of_forall fun ω => by
    simpa only [one_div] using
      reciprocal_jump_rates_not_summable_of_bounded rate (fun k => Z k ω) C hC hr hb

end ProSto.Poisson
