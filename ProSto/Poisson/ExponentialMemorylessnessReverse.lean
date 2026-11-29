import ProSto.Poisson.ExponentialConditionalLawToTail
import ProSto.Poisson.ExponentialTailPowerComplete
import ProSto.Poisson.SurvivalTailTendsToZero
import ProSto.Poisson.ExponentialLawFromSurvival
import ProSto.Poisson.ExponentialMeasureMemoryless

/-!
# Memorylessness characterizes the exponential law

Source: `ch-poisson.tex`, Lemma `expmem`, converse proof, lines 176–185. The
proof follows the source order: conditional laws give a multiplicative tail;
the tail is antitone and right-continuous; the integer/rational argument gives
a real power; tails vanishing at infinity make its base strictly less than
one; finally survival tails identify the measure.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson.ExponentialMemorylessnessReverse

/-- Real-valued survival function associated to a probability measure. -/
def survivalReal (μ : Measure ℝ) (t : ℝ) : ℝ := (μ (Ioi t)).toReal

/-- Continuity from below of the sets `Ioi (t + 1/(n+1))` gives right-
continuity of the survival function at every nonnegative time. -/
theorem survivalReal_rightContinuous
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (t : ℝ) (_ht : 0 ≤ t) :
    Filter.Tendsto (survivalReal μ) (𝓝[Set.Ioi t] t) (𝓝 (survivalReal μ t)) := by
  let tails : ℕ → Set ℝ := fun n => Ioi (t + 1 / ((n : ℝ) + 1))
  have tails_mono : Monotone tails := by
    intro n m hnm
    apply Ioi_subset_Ioi
    have hden : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ hnm
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hrecip : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hnpos hden
    linarith
  have tails_union : (⋃ n : ℕ, tails n) = Ioi t := by
    ext x
    simp only [mem_iUnion, tails, mem_Ioi]
    constructor
    · rintro ⟨n, hx⟩
      have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hxt
      have hgap : 0 < x - t := sub_pos.mpr hxt
      have hrecip_tendsto :
          Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
            atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨n, hn⟩ :=
        (hrecip_tendsto.eventually (Iio_mem_nhds hgap)).exists
      refine ⟨n, ?_⟩
      change t + 1 / ((n : ℝ) + 1) < x
      linarith
  have hmeasure :
      Filter.Tendsto (fun n : ℕ => μ (tails n)) atTop
        (𝓝 (μ (Ioi t))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) tails_mono
    rw [tails_union] at h
    convert h using 1
    · funext n
      rfl
  have hsequence :
      Filter.Tendsto
        (fun n : ℕ => survivalReal μ (t + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (survivalReal μ t)) := by
    change Filter.Tendsto (fun n : ℕ => (μ (tails n)).toReal)
      atTop (𝓝 ((μ (Ioi t)).toReal))
    exact (ENNReal.tendsto_toReal (measure_ne_top μ (Ioi t))).comp hmeasure
  rw [tendsto_order]
  constructor
  · intro b hb
    have hsequence_eventually :
        ∀ᶠ n : ℕ in atTop,
          b < survivalReal μ (t + 1 / ((n : ℝ) + 1)) :=
      hsequence.eventually (Ioi_mem_nhds hb)
    obtain ⟨N, hN⟩ := hsequence_eventually.exists
    have hεpos : 0 < 1 / ((N : ℝ) + 1) := by positivity
    have hupper : t < t + 1 / ((N : ℝ) + 1) := by linarith
    have hnear_nhds : ∀ᶠ x in 𝓝 t,
        x < t + 1 / ((N : ℝ) + 1) := Iio_mem_nhds hupper
    have hnear : ∀ᶠ x in 𝓝[Set.Ioi t] t,
        x < t + 1 / ((N : ℝ) + 1) := hnear_nhds.filter_mono inf_le_left
    filter_upwards [hnear, self_mem_nhdsWithin] with x hxupper hxt
    have hsubset : Ioi (t + 1 / ((N : ℝ) + 1)) ⊆ Ioi x :=
      Ioi_subset_Ioi hxupper.le
    have hmeasure_mono := measure_mono (μ := μ) hsubset
    have hreal_mono := ENNReal.toReal_mono
      (measure_ne_top μ (Ioi x)) hmeasure_mono
    exact lt_of_lt_of_le (by simpa [survivalReal] using hN) hreal_mono
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with x hxt
    have hsubset : Ioi x ⊆ Ioi t := Ioi_subset_Ioi hxt.le
    have hmeasure_mono := measure_mono (μ := μ) hsubset
    have hreal_mono := ENNReal.toReal_mono
      (measure_ne_top μ (Ioi t)) hmeasure_mono
    exact lt_of_le_of_lt (by simpa [survivalReal] using hreal_mono) hb

/-- The source's reverse implication: a nonnegative waiting-time law with the
memoryless conditional-law identity is an exponential law with positive
rate. The support and positive initial-tail assumptions record the source
domain; positivity of every later conditioning tail is derived from the law
identity itself. -/
theorem memoryless_law_is_exponential
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supported_on_nonneg : μ (Iio 0) = 0)
    (positive_initial_tail : 0 < μ (Ioi 0))
    (conditional_law : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ) :
    ∃ rate : ℝ, 0 < rate ∧ μ = ProbabilityTheory.expMeasure rate := by
  have positive_tails : ∀ t, 0 ≤ t → μ (Ioi t) ≠ 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      exact ne_of_gt positive_initial_tail
    · by_contra hzero
      have hcond_univ : ProbabilityTheory.cond μ (Ioi t) Set.univ = 1 := by
        have h := congrArg (fun ν : Measure ℝ => ν Set.univ) (conditional_law t ht)
        rw [Measure.map_apply (by fun_prop) MeasurableSet.univ] at h
        simpa using h
      have hcond_zero : ProbabilityTheory.cond μ (Ioi t) Set.univ = 0 := by
        rw [ProbabilityTheory.cond_apply' MeasurableSet.univ μ, inter_univ, hzero]
        simp
      rw [hcond_zero] at hcond_univ
      norm_num at hcond_univ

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

end ProSto.Poisson.ExponentialMemorylessnessReverse
