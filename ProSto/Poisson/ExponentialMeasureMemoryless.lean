import Mathlib.Probability.Distributions.Exponential

-- The proof needs local typeclass instances for conditional probability measures.
-- Lean's style linter recommends `let` for proposition-valued instances, but
-- those declarations must be registered locally for the measure API.
set_option linter.style.haveILetI false

/-!
# Memorylessness of the exponential law from its tail formula

Source: `ch-poisson.tex`, proof of Lemma `expmem`, lines 171–176. We compute
the tail of the translated conditional measure from `cond_apply'`, use the
exponential survival formula, and identify measures by their values on `Iic`.
No memorylessness theorem is invoked.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Poisson.ExponentialMeasureMemoryless

/-- The exponential distribution has survival tail `exp(-rate * t)` for
nonnegative thresholds. This is derived from Mathlib's CDF formula. -/
theorem expMeasure_tail_formula (rate : ℝ) (hrate : 0 < rate)
    (t : ℝ) (ht : 0 ≤ t) :
    ProbabilityTheory.expMeasure rate (Ioi t) =
      ENNReal.ofReal (Real.exp (-rate * t)) := by
  let μ : Measure ℝ := ProbabilityTheory.expMeasure rate
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hIic : ProbabilityTheory.expMeasure rate (Iic t) =
      ENNReal.ofReal (1 - Real.exp (-rate * t)) := by
    rw [← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.expMeasure rate) t,
      ProbabilityTheory.cdf_expMeasure_eq hrate t]
    simp [ht]
  have complement_Ioi : Ioi t = (Iic t)ᶜ := by
    ext x
    simp only [mem_Ioi, mem_compl_iff, mem_Iic]
    constructor <;> intro h <;> linarith
  have hexp_le_one : Real.exp (-rate * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hrate.le ht]
  calc
    ProbabilityTheory.expMeasure rate (Ioi t) = μ (Iic t)ᶜ := by
      rw [complement_Ioi]
    _ = ProbabilityTheory.expMeasure rate Set.univ -
        ProbabilityTheory.expMeasure rate (Iic t) := by
      change μ (Iic t)ᶜ = μ Set.univ - μ (Iic t)
      exact measure_compl measurableSet_Iic
        (measure_ne_top (ProbabilityTheory.expMeasure rate) (Iic t))
    _ = 1 - ENNReal.ofReal (1 - Real.exp (-rate * t)) := by
      rw [measure_univ, hIic]
    _ = ENNReal.ofReal (Real.exp (-rate * t)) := by
      rw [ENNReal.ofReal_sub 1 (Real.exp_nonneg _), ENNReal.ofReal_one]
      exact ENNReal.sub_sub_cancel (by simp)
        (ENNReal.ofReal_le_one.mpr hexp_le_one)

/-- The conditional and shifted exponential measure has the same survival
tails as the original exponential measure. This calculation is precisely the
quotient-of-tails proof from the source. -/
theorem shifted_conditional_tails
    (rate : ℝ) (hrate : 0 < rate) (t : ℝ) (ht : 0 ≤ t) :
    ∀ s, 0 ≤ s →
      ((ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi t)).map
        (fun x : ℝ => x - t)) (Ioi s) = ProbabilityTheory.expMeasure rate (Ioi s) := by
  intro s hs
  let μ : Measure ℝ := ProbabilityTheory.expMeasure rate
  have exp_tail_positive (u : ℝ) (hu : 0 ≤ u) : μ (Ioi u) ≠ 0 := by
    rw [show μ = ProbabilityTheory.expMeasure rate by rfl,
      expMeasure_tail_formula rate hrate u hu]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have shift_preimage :
      Ioi t ∩ (fun x : ℝ => x - t) ⁻¹' Ioi s = Ioi (t + s) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_preimage]
    constructor
    · rintro ⟨htx, hsx⟩
      linarith
    · intro h
      constructor <;> linarith
  have conditional_tail_formula :
      ((ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t)) (Ioi s) =
        μ (Ioi (t + s)) / μ (Ioi t) := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have hpre_measurable : MeasurableSet ((fun x : ℝ => x - t) ⁻¹' Ioi s) :=
      measurableSet_Ioi.preimage (by fun_prop)
    rw [ProbabilityTheory.cond_apply' hpre_measurable μ, shift_preimage]
    simp [div_eq_mul_inv, mul_comm]
  have exp_addition :
      Real.exp (-rate * (t + s)) =
        Real.exp (-rate * t) * Real.exp (-rate * s) := by
    calc
      Real.exp (-rate * (t + s)) = Real.exp ((-rate * t) + (-rate * s)) := by
        congr 1
        ring
      _ = Real.exp (-rate * t) * Real.exp (-rate * s) := Real.exp_add _ _
  have quotient_tail_formula :
      μ (Ioi (t + s)) / μ (Ioi t) = μ (Ioi s) := by
    have hnum : μ (Ioi (t + s)) =
        ENNReal.ofReal (Real.exp (-rate * (t + s))) := by
      change ProbabilityTheory.expMeasure rate (Ioi (t + s)) = _
      exact expMeasure_tail_formula rate hrate (t + s) (add_nonneg ht hs)
    have hden : μ (Ioi t) = ENNReal.ofReal (Real.exp (-rate * t)) := by
      change ProbabilityTheory.expMeasure rate (Ioi t) = _
      exact expMeasure_tail_formula rate hrate t ht
    have htail_s : μ (Ioi s) = ENNReal.ofReal (Real.exp (-rate * s)) := by
      change ProbabilityTheory.expMeasure rate (Ioi s) = _
      exact expMeasure_tail_formula rate hrate s hs
    have denominator_ne_zero : ENNReal.ofReal (Real.exp (-rate * t)) ≠ 0 := by
      rw [← hden]
      exact exp_tail_positive t ht
    rw [hnum, hden, htail_s, exp_addition,
      ENNReal.ofReal_mul (le_of_lt (Real.exp_pos (-rate * t))), mul_comm]
    exact ENNReal.mul_div_cancel_right
      denominator_ne_zero ENNReal.ofReal_ne_top
  calc
    ((ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi t)).map
        (fun x : ℝ => x - t)) (Ioi s) =
        μ (Ioi (t + s)) / μ (Ioi t) := conditional_tail_formula
    _ = μ (Ioi s) := quotient_tail_formula
    _ = ProbabilityTheory.expMeasure rate (Ioi s) := rfl

/-- Full memorylessness identity for the exponential measure, proved by
comparing shifted conditional tails and then extensionality on `Iic`. -/
theorem expMeasure_is_memoryless
    (rate : ℝ) (hrate : 0 < rate) (t : ℝ) (ht : 0 ≤ t) :
    (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate) (Ioi t)).map
      (fun x : ℝ => x - t) = ProbabilityTheory.expMeasure rate := by
  let μ : Measure ℝ := ProbabilityTheory.expMeasure rate
  let shifted : Measure ℝ :=
    (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t)
  have hμprob : IsProbabilityMeasure μ := by
    dsimp [μ]
    exact ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure μ := hμprob
  have ht_pos : μ (Ioi t) ≠ 0 := by
    rw [show μ = ProbabilityTheory.expMeasure rate by rfl,
      expMeasure_tail_formula rate hrate t ht]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have shifted_univ : shifted Set.univ = 1 := by
    change (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) Set.univ = 1
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    have hcond_univ : ProbabilityTheory.cond μ (Ioi t) Set.univ = 1 := by
      rw [ProbabilityTheory.cond_apply' MeasurableSet.univ μ, inter_univ]
      exact ENNReal.inv_mul_cancel ht_pos (measure_ne_top μ (Ioi t))
    exact hcond_univ
  letI : IsProbabilityMeasure shifted := ⟨shifted_univ⟩
  have icc_agree : ∀ a : ℝ, shifted (Iic a) = μ (Iic a) := by
    intro a
    by_cases ha : a < 0
    · have shifted_zero : shifted (Iic a) = 0 := by
        change (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) (Iic a) = 0
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        have hpre_measurable : MeasurableSet ((fun x : ℝ => x - t) ⁻¹' Iic a) :=
          measurableSet_Iic.preimage (by fun_prop)
        rw [ProbabilityTheory.cond_apply' hpre_measurable μ]
        have hintersection :
            Ioi t ∩ (fun x : ℝ => x - t) ⁻¹' Iic a = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_Ioi, mem_preimage, mem_Iic,
            mem_empty_iff_false, iff_false]
          rintro ⟨htx, hxa⟩
          linarith
        rw [hintersection]
        simp
      have μ_zero : μ (Iic a) = 0 := by
        have hcdf : ProbabilityTheory.cdf μ a = 0 := by
          rw [show μ = ProbabilityTheory.expMeasure rate by rfl,
            ProbabilityTheory.cdf_expMeasure_eq hrate a]
          split_ifs with h
          · exact False.elim ((not_le_of_gt ha) h)
          · rfl
        rw [← ProbabilityTheory.ofReal_cdf μ a, hcdf]
        simp
      rw [shifted_zero, μ_zero]
    · have ha_nonneg : 0 ≤ a := le_of_not_gt ha
      have shifted_complement : Iic a = (Ioi a)ᶜ := by
        ext x
        simp only [mem_Iic, mem_compl_iff, mem_Ioi]
        constructor <;> intro h <;> linarith
      have μ_complement : Iic a = (Ioi a)ᶜ := shifted_complement
      have shifted_tail : shifted (Ioi a) = μ (Ioi a) := by
        simpa [shifted, μ] using
          shifted_conditional_tails rate hrate t ht a ha_nonneg
      calc
        shifted (Iic a) = shifted (Ioi a)ᶜ := by rw [shifted_complement]
        _ = shifted Set.univ - shifted (Ioi a) :=
          measure_compl measurableSet_Ioi (measure_ne_top shifted (Ioi a))
        _ = μ Set.univ - μ (Ioi a) := by rw [shifted_univ, shifted_tail, measure_univ]
        _ = μ (Ioi a)ᶜ := by
          symm
          exact measure_compl measurableSet_Ioi (measure_ne_top μ (Ioi a))
        _ = μ (Iic a) := by rw [← μ_complement]
  have hμfinite : IsFiniteMeasure shifted := inferInstance
  have hμ_exp : shifted = μ := Measure.ext_of_Iic shifted μ icc_agree
  simpa [shifted, μ] using hμ_exp

end ProSto.Poisson.ExponentialMeasureMemoryless
