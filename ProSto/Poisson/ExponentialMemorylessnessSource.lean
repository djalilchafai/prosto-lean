import ProSto.Poisson.ExponentialMemorylessnessReverse
import ProSto.Poisson.ExponentialTailPositivity

/-! Full source-premise memorylessness characterization `expmem`,
ch-poisson.tex:157–193. Positivity of survival tails follows the printed
small-time continuity and integer-multiple argument. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace ProSto.Poisson

/-- For a nonnegative non-Dirac probability law, the initial survival tail is
positive. No survival or conditioning positivity is assumed separately. -/
theorem initial_tail_pos_of_nonnegative_nonDirac
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hSupport : μ (Iio 0) = 0) (hNotDirac : μ ≠ Measure.dirac 0) :
    0 < μ (Ioi 0) := by
  by_contra h
  have hTail : μ (Ioi 0) = 0 := le_antisymm (le_of_not_gt h) bot_le
  have hAE : (id : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := by
    change ∀ᵐ x ∂μ, x = 0
    rw [ae_iff]
    have hs : {x : ℝ | ¬ x = 0} = Iio 0 ∪ Ioi 0 := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt
    rw [hs]
    apply le_antisymm _ bot_le
    calc
      μ (Iio 0 ∪ Ioi 0) ≤ μ (Iio 0) + μ (Ioi 0) := measure_union_le _ _
      _ = 0 := by rw [hSupport, hTail]; simp
  apply hNotDirac
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (fun _ : ℝ => (0 : ℝ)) := Measure.map_congr hAE
    _ = Measure.dirac 0 := by simp

/-- Derive the source multiplicative survival equation, including zero-tail
cases, before proving that those zero cases are impossible. -/
theorem memoryless_survival_multiplicative
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hLaw : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    μ (Ioi (s + t)) = μ (Ioi s) * μ (Ioi t) := by
  by_cases hz : μ (Ioi s) = 0
  · have hsum : μ (Ioi (s + t)) = 0 :=
      le_antisymm ((measure_mono (Ioi_subset_Ioi (by linarith))).trans_eq hz) bot_le
    rw [hsum, hz, zero_mul]
  · have htest := congrArg (fun ν : Measure ℝ => ν (Ioi t)) (hLaw s hs)
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi,
      ProbabilityTheory.cond_apply' (measurableSet_Ioi.preimage (by fun_prop)) μ] at htest
    have hset : Ioi s ∩ (fun x : ℝ => x - s) ⁻¹' Ioi t = Ioi (s + t) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Ioi]
      constructor
      · rintro ⟨h₁, h₂⟩
        linarith
      · intro h
        constructor <;> linarith
    rw [hset] at htest
    have hq : μ (Ioi (s + t)) / μ (Ioi s) = μ (Ioi t) := by
      simpa only [div_eq_mul_inv, mul_comm] using htest
    calc
      μ (Ioi (s + t)) = μ (Ioi s) * (μ (Ioi (s + t)) / μ (Ioi s)) :=
        (ENNReal.mul_div_cancel hz (measure_ne_top μ _)).symm
      _ = μ (Ioi s) * μ (Ioi t) := by rw [hq]

/-- The precise source small-ε proof of positivity at every conditioning time. -/
theorem memoryless_source_positive_tails
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInitial : 0 < μ (Ioi 0))
    (hLaw : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ) :
    ∀ t, 0 ≤ t → μ (Ioi t) ≠ 0 := by
  let G := ExponentialMemorylessnessReverse.survivalReal μ
  have h0 : 0 < G 0 := ENNReal.toReal_pos hInitial.ne' (measure_ne_top μ _)
  have hmul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : G (s + t) = G s * G t := by
    change (μ (Ioi (s + t))).toReal = (μ (Ioi s)).toReal * (μ (Ioi t)).toReal
    rw [memoryless_survival_multiplicative μ hLaw s t hs ht, ENNReal.toReal_mul]
  have hanti (s t : ℝ) (_hs : 0 ≤ s) (hst : s ≤ t) : G t ≤ G s :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioi_subset_Ioi hst))
  have hcont := ExponentialMemorylessnessReverse.survivalReal_rightContinuous μ 0 le_rfl
  have hpos := ExponentialTailPositivity.positive_tail_of_rightContinuous_zero G h0 hmul hanti hcont
  intro t ht hz
  have hp := hpos t ht
  change 0 < (μ (Ioi t)).toReal at hp
  simp only [hz, ENNReal.toReal_zero, lt_self_iff_false] at hp

open ExponentialMemorylessnessReverse in
/-- The reverse source implication with both source domain assumptions only.
The printed continuity/integer-multiple positivity step precedes the rational
power identification and vanishing-tail argument. -/
theorem memoryless_nonDirac_law_is_exponential
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supported_on_nonneg : μ (Iio 0) = 0) (hNotDirac : μ ≠ Measure.dirac 0)
    (conditional_law : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ) :
    ∃ rate : ℝ, 0 < rate ∧ μ = ProbabilityTheory.expMeasure rate := by
  have positive_initial_tail := initial_tail_pos_of_nonnegative_nonDirac μ supported_on_nonneg hNotDirac
  have positive_tails := memoryless_source_positive_tails μ positive_initial_tail conditional_law
  let G : ℝ → ℝ := survivalReal μ

  have tail_quotient :=
    ExponentialConditionalLawToTail.conditional_law_implies_tail_quotient
      μ supported_on_nonneg positive_tails conditional_law
  have G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t := by
    intro s t hs ht
    have htail := tail_quotient t s ht hs
    have hmult : μ (Ioi (t + s)) = μ (Ioi t) * μ (Ioi s) := by
      calc
        μ (Ioi (t + s)) = μ (Ioi t) *
            (μ (Ioi (t + s)) / μ (Ioi t)) := by
              symm
              exact ENNReal.mul_div_cancel (positive_tails t ht)
                (measure_ne_top μ (Ioi t))
        _ = μ (Ioi t) * μ (Ioi s) := by rw [htail]
    change (μ (Ioi (s + t))).toReal =
      (μ (Ioi s)).toReal * (μ (Ioi t)).toReal
    rw [show s + t = t + s by ring, hmult, ENNReal.toReal_mul]
    ring

  have G_antitone : ∀ s t, 0 ≤ s → s ≤ t → G t ≤ G s := by
    intro s t hs hst
    change (μ (Ioi t)).toReal ≤ (μ (Ioi s)).toReal
    apply ENNReal.toReal_mono (measure_ne_top μ (Ioi s))
    exact measure_mono (Ioi_subset_Ioi hst)

  have G_zero_pos : 0 < G 0 := by
    change 0 < (μ (Ioi 0)).toReal
    exact ENNReal.toReal_pos (ne_of_gt positive_initial_tail)
      (measure_ne_top μ (Ioi 0))

  have G_rightContinuous : ∀ t, 0 ≤ t →
      Filter.Tendsto G (𝓝[Set.Ioi t] t) (𝓝 (G t)) := by
    intro t ht
    exact survivalReal_rightContinuous μ t ht

  have G_power := ExponentialTailPowerComplete.tail_eq_rpow_one
    G G_zero_pos G_mul G_antitone G_rightContinuous

  have G_vanishes : Filter.Tendsto G atTop (𝓝 0) := by
    have h := SurvivalTailTendsToZero.survival_tends_to_zero μ
    change Filter.Tendsto (fun t : ℝ => (μ (Ioi t)).toReal) atTop (𝓝 0)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

  have hExp :=
    ExponentialTailRational.exponential_tail_of_power_law_and_vanishing
      G (fun t ht => by
        change 0 < (μ (Ioi t)).toReal
        exact ENNReal.toReal_pos (positive_tails t ht)
          (measure_ne_top μ (Ioi t)))
      G_power G_vanishes
  let rate : ℝ := ExponentialTailRational.exponentialRate G
  have hrate : 0 < rate := hExp.1
  have hG_exp : ∀ t, 0 ≤ t → G t = Real.exp (-rate * t) := by
    simpa [rate] using hExp.2

  have survival_tails_agree : ∀ t, 0 ≤ t →
      μ (Ioi t) = ProbabilityTheory.expMeasure rate (Ioi t) := by
    intro t ht
    have hreal : (μ (Ioi t)).toReal = Real.exp (-rate * t) := by
      exact hG_exp t ht
    calc
      μ (Ioi t) = ENNReal.ofReal ((μ (Ioi t)).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ (Ioi t))).symm
      _ = ENNReal.ofReal (Real.exp (-rate * t)) := by rw [hreal]
      _ = ProbabilityTheory.expMeasure rate (Ioi t) :=
        (ExponentialMeasureMemoryless.expMeasure_tail_formula rate hrate t ht).symm

  have hμ := ExponentialLawFromSurvival.eq_expMeasure_of_survival_tails μ
    supported_on_nonneg rate hrate survival_tails_agree
  exact ⟨rate, hrate, hμ⟩

/-- Full `expmem`: a nonnegative law different from δ₀ is exponential exactly
when every residual conditional law is unchanged. -/
theorem exponential_memorylessness_source_iff
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hSupport : μ (Iio 0) = 0) (hNotDirac : μ ≠ Measure.dirac 0) :
    (∃ rate : ℝ, 0 < rate ∧ μ = ProbabilityTheory.expMeasure rate) ↔
      (∀ t, 0 ≤ t → (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ) := by
  constructor
  · rintro ⟨rate, hrate, rfl⟩ t ht
    exact ExponentialMeasureMemoryless.expMeasure_is_memoryless rate hrate t ht
  · exact memoryless_nonDirac_law_is_exponential μ hSupport hNotDirac

end ProSto.Poisson
