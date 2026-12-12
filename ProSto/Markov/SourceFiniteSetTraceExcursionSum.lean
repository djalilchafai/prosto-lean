import ProSto.Markov.FiniteSetOriginalReturnExpectation

/-! Exact decomposition of the original return time into excursions before the trace returns. -/

open MeasureTheory Classical
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Each inter-visit length equals the difference of the two observed times. -/
theorem finite_set_trace_excursion_difference (F : Set E) (x : F) (w : ℕ → E)
    (k t v : ℕ) (ht : actualSuccessiveSetReturn F k w = some t)
    (hv : actualSuccessiveSetReturn F (k+1) w = some v) :
    t < v ∧ actualFiniteSetExcursionDuration F x k w = (v-t : ℕ) := by
  have hnext := actualSuccessiveSetReturn_step F k t w ht
  rw [hv] at hnext
  have hshift : constructCmRandomTimeShift (actualSuccessiveSetReturnTime F k) x.val w =
      fun i => w (t+i) := by
    funext i
    simp [constructCmRandomTimeShift,actualSuccessiveSetReturnTime,ht]
  cases hu : actualFirstPositiveSetHit F (fun i => w (t+i)) with
  | none => simp [hu] at hnext
  | some u =>
    have he : v = t+u := Option.some.inj (by simpa [hu] using hnext)
    have hp := ((actualFirstPositiveSetHit_eq_some_iff F _ u).mp hu).1
    refine ⟨by omega, ?_⟩
    unfold actualFiniteSetExcursionDuration
    rw [returnTimeCount_eq_optionNatToENNReal_path,hshift,hu]
    simp [optionNatToENNReal,he]

private theorem visit_rank_identifies_time (F : Set E) (w : ℕ → E) (n : ℕ)
    (hn : 0 < n) (hm : w n ∈ F) :
    0 < positiveSetVisitCount F w n ∧
    actualSuccessiveSetReturn F (positiveSetVisitCount F w n) w = some n := by
  cases n with
  | zero => omega
  | succ n =>
    have hcount := positiveSetVisitCount_succ F w n
    rw [ite_eq_left hm] at hcount
    refine ⟨by omega, (actualSuccessiveSetReturn_eq_some_iff F _ _ w).mpr ⟨le_rfl, ?_⟩⟩
    intro j hj
    exact (positiveSetVisitCount_monotone F w (Nat.le_of_lt_succ hj)).trans_lt (by omega)

/-- At each finite first trace return, its original time is the first positive visit
to the root. Every earlier original visit to the root also has an earlier trace rank. -/
theorem finite_set_trace_excursions_sum_to_first_return (F : Set E) (x : F) (w : ℕ → E)
    (hvisits : ∀ k, ∃ t, actualSuccessiveSetReturn F k w = some t ∧ w t ∈ F)
    (hreturn : ∃ s, actualFiniteSetTraceFirstReturn F x w = some s) :
    optionNatToENNReal (actualFirstReturn x.val w) =
      ∑' k, if beforeReturnTime (actualFiniteSetTraceFirstReturn F x) k w then
        actualFiniteSetExcursionDuration F x k w else 0 := by
  classical
  choose c hc using hvisits
  obtain ⟨s, hs⟩ := hreturn
  have hf := actualFirstReturn_isFirstHitFamily x (actualFiniteSetTraceInF F x w)
  change actualFirstReturn x (actualFiniteSetTraceInF F x w) = some s at hs
  simp only [IsFirstHitTime,hs] at hf
  have hpos := (actualSuccessiveSetReturn_endpoint F s (c s) w hf.1 (hc s).1).1
  have hx : w (c s) = x.val := congrArg Subtype.val
    ((actualFiniteSetTraceInF_of_finite F x w s (c s) (hc s).1 (hc s).2).symm.trans hf.2.1)
  have hvisit : ∃ t, 0 < t ∧ w t = x.val := ⟨c s,hpos,hx⟩
  have hclock : Nat.find hvisit = c s := by
    refine le_antisymm (Nat.find_min' hvisit ⟨hpos,hx⟩) ?_
    by_contra! hlt
    let t := Nat.find hvisit
    have ht := Nat.find_spec hvisit
    have htF : w t ∈ F := ht.2 ▸ x.prop
    obtain ⟨hj,hrank⟩ := visit_rank_identifies_time F w t ht.1 htF
    let j := positiveSetVisitCount F w t
    have hjs : j < s := (actualSuccessiveSetReturn_spec F s (c s) w (hc s).1).2 t hlt
    apply hf.2.2 j hj hjs
    exact (actualFiniteSetTraceInF_of_finite F x w j t hrank htF).trans (Subtype.ext ht.2)
  have hret : actualFirstReturn x.val w = some (c s) := by
    simp [actualFirstReturn,hvisit,hclock]
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, actualFiniteSetExcursionDuration F x k w =
      (c n : ℝ≥0∞) := by
    induction n with
    | zero =>
      have hc0 := Option.some.inj ((hc 0).1.symm.trans (actualSuccessiveSetReturn_zero F w))
      simp [hc0]
    | succ k ih =>
      obtain ⟨hlt,hu⟩ := finite_set_trace_excursion_difference F x w k _ _ (hc k).1 (hc (k+1)).1
      rw [Finset.sum_range_succ,ih,hu,← Nat.cast_add]
      exact congrArg (fun m : ℕ => (m : ℝ≥0∞)) (Nat.add_sub_of_le hlt.le)
  rw [hret]
  change (c s : ℝ≥0∞) = _
  rw [← hsum s, sum_eq_tsum_indicator]
  apply tsum_congr
  intro k
  change actualFiniteSetTraceFirstReturn F x w = some s at hs
  simp [Set.indicator, beforeReturnTime, hs]


/-- Taking the nonnegative integrals gives the return-mean series and, term by
term, the partition according to the observed endpoint of each excursion. -/
theorem finite_set_trace_excursion_expectation_identities [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ a b : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n a b)
    (F : Set E) (hF : F.Finite) (x : F)
    (hmean : ∀ y ∈ F, canonicalMeanPositiveSetHit K hK F y < ⊤) :
    let P := (canonicalSourceLawFrom K hK x).measure
    let A := fun k => {w | beforeReturnTime (actualFiniteSetTraceFirstReturn F x) k w}
    let U := actualFiniteSetExcursionDuration F x
    (∀ᵐ w ∂P, optionNatToENNReal (actualFirstReturn x.val w) = ∑' k, (A k).indicator (U k) w) ∧
    canonicalMeanReturnTime K hK x = ∑' k, ∫⁻ w, (A k).indicator (U k) w ∂P ∧
    (∀ k, (∫⁻ w, (A k).indicator (U k) w ∂P) =
      ∑' y : F, ∫⁻ w, (A k ∩ {v | actualFiniteSetTraceInF F x v k = y}).indicator (U k) w ∂P) ∧
    ∃ M : ℝ≥0∞, M < ⊤ ∧ canonicalMeanReturnTime K hK x ≤ M * actualFiniteSetTraceMeanReturn K hK F x ∧
      actualFiniteSetTraceMeanReturn K hK F x < ⊤ := by
  classical
  intro P A U
  have hA (k : ℕ) : MeasurableSet (A k) :=
    (actualSuccessiveSetReturnTime_isStoppingTime F k).measurableSpace_le _
      (traceBeforeReturn_stopped_measurable F x k)
  have hU := actualFiniteSetExcursionDuration_measurable F x
  have hpart (k : ℕ) (y : F) : MeasurableSet (A k ∩ {v | actualFiniteSetTraceInF F x v k = y}) :=
    (hA k).inter ((measurableSet_singleton y).preimage
      ((measurable_pi_apply k).comp (actualFiniteSetTraceInF_measurable F x)))
  have he : ∀ᵐ w ∂P, optionNatToENNReal (actualFirstReturn x.val w) =
      ∑' k, (A k).indicator (U k) w := by
    filter_upwards [canonical_successiveSetReturns_finite_ae K hK F hmean x,
      actualFiniteSetTraceFirstReturn_finite_ae K hK hirr F hF hmean x] with w hw hs
    simpa [A,U,Set.indicator] using finite_set_trace_excursions_sum_to_first_return F x w hw hs
  refine ⟨he, (lintegral_congr_ae he).trans (lintegral_tsum fun k =>
    ((hU k).indicator (hA k)).aemeasurable), ?_, ?_⟩
  · intro k
    rw [← lintegral_tsum (fun y : F => ((hU k).indicator (hpart k y)).aemeasurable)]
    apply lintegral_congr
    intro w
    rw [tsum_eq_single (actualFiniteSetTraceInF F x w k)]
    · by_cases h : w ∈ A k <;> simp [Set.indicator,h,U]
    · intro y hy
      simp [Set.indicator,Ne.symm hy]
  · obtain ⟨M,hM,hbound⟩ := finiteSet_excursion_mean_bound K hK F hF hmean
    exact ⟨M,hM,canonicalMeanReturnTime_le_traceMeanReturn K hK hirr F hF hmean x M hbound,
      actualFiniteSetTraceMeanReturn_lt_top K hK hirr F hF hmean x⟩

end ProSto.Markov
