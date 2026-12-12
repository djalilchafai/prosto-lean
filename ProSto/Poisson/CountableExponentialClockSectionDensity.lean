import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ProSto.Poisson.CountableExponentialClockSectionEvaluation
import ProSto.Poisson.ExponentialMeasureMemoryless

/-!
# Density evaluation of the countable section

Source: `exp-compet`, `ch-poisson.tex`, lines 1853–1867. This module evaluates
the measure-theoretic section by converting the exponential law to its density
and retaining the course's real section integral as a named intermediate step.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- The section integrand becomes the exponential of the sum of the other
rates at every nonnegative section point. -/
theorem exponential_clock_section_tprod_tail
    (otherRates : ℕ → ℝ) (x : ℝ)
    (hOther : ∀ i, 0 < otherRates i)
    (hSummable : Summable otherRates) (hx : 0 ≤ x) :
    ∏' i, expMeasure (otherRates i) (Ioi x) =
      ENNReal.ofReal (Real.exp (-(∑' i, otherRates i) * x)) := by
  have hEach (i : ℕ) : expMeasure (otherRates i) (Ioi x) =
      ENNReal.ofReal (Real.exp (-otherRates i * x)) :=
    ExponentialMeasureMemoryless.expMeasure_tail_formula
      (otherRates i) (hOther i) x hx
  have hfun : (fun i => expMeasure (otherRates i) (Ioi x)) =
      (fun i => ENNReal.ofReal (Real.exp (-otherRates i * x))) := by
    funext i
    exact hEach i
  rw [hfun]
  exact exponential_tail_tprod_eq_ofReal otherRates x
    (fun i => (hOther i).le) hSummable hx

/-- The ENNReal section integral is the ENNReal image of the course's real
section integral. The proof changes from the exponential law to its density,
identifies the product of survival tails, and retains the real integral as an
explicit intermediate expression. -/
theorem countable_exponential_section_lintegral_eq_ofReal
    (rate : ℝ) (otherRates : ℕ → ℝ) (t : ℝ)
    (hRate : 0 < rate) (hOther : ∀ i, 0 < otherRates i)
    (hOtherSummable : Summable otherRates) (ht : 0 ≤ t) :
    (∫⁻ x, (if t ≤ x then
      ∏' i, expMeasure (otherRates i) (Ioi x) else 0) ∂expMeasure rate) =
      ENNReal.ofReal (∫ x in Ioi t,
        rate * Real.exp (-(rate + ∑' i, otherRates i) * x)) := by
  let total : ℝ := rate + ∑' i, otherRates i
  let q : ℝ → ℝ≥0∞ := fun x =>
    if t ≤ x then ENNReal.ofReal (Real.exp (-(∑' i, otherRates i) * x)) else 0
  have hq : Measurable q := by
    dsimp [q]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const
  have hq_eq (x : ℝ) :
      (if t ≤ x then ∏' i, expMeasure (otherRates i) (Ioi x) else 0) = q x := by
    by_cases htx : t ≤ x
    · have hx : 0 ≤ x := le_trans ht htx
      simp [q, htx, exponential_clock_section_tprod_tail otherRates x hOther
        hOtherSummable hx]
    · simp [q, htx]
  have hpdf_meas : Measurable (ProbabilityTheory.gammaPDF 1 rate) := by
    change Measurable (fun x => ENNReal.ofReal
      (ProbabilityTheory.gammaPDFReal 1 rate x))
    exact ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal 1 rate)
  have hpdf (x : ℝ) :
      ProbabilityTheory.gammaPDF 1 rate x = ENNReal.ofReal
        (if 0 ≤ x then rate * Real.exp (-(rate * x)) else 0) := by
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx]
      simp [hx, Real.Gamma_one]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [ProbabilityTheory.gammaPDF_of_neg hx']
      simp [hx]
  let f : ℝ → ℝ := fun x => if t ≤ x then rate * Real.exp (-total * x) else 0
  have hfmeas : Measurable f := by
    dsimp [f]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const
  have hprodPdf (x : ℝ) :
      ProbabilityTheory.gammaPDF 1 rate x * q x = ENNReal.ofReal (f x) := by
    by_cases htx : t ≤ x
    · have hx : 0 ≤ x := le_trans ht htx
      rw [hpdf x]
      simp only [ite_eq_left hx, q, ite_eq_left htx, f, ite_eq_left htx]
      rw [← ENNReal.ofReal_mul'
        (show 0 ≤ Real.exp (-(∑' i, otherRates i) * x) from by positivity)]
      apply congrArg ENNReal.ofReal
      calc
        rate * Real.exp (-(rate * x)) *
            Real.exp (-(∑' i, otherRates i) * x) =
          rate * (Real.exp (-(rate * x)) *
            Real.exp (-(∑' i, otherRates i) * x)) := by ring
        _ = rate * Real.exp (-(rate * x) + (-(∑' i, otherRates i) * x)) := by
          rw [← Real.exp_add]
        _ = rate * Real.exp (-total * x) := by
          congr 2
          dsimp [total]
          ring
    · simp [q, f, htx]
  have hfIntegrableOn :
      IntegrableOn (fun x : ℝ => rate * Real.exp (-total * x)) (Ioi t) := by
    have hsumNonneg : 0 ≤ ∑' i, otherRates i :=
      tsum_nonneg (fun i => (hOther i).le)
    have htotalPos : 0 < total := by
      dsimp [total]
      linarith
    have hExp : IntegrableOn (fun x : ℝ => Real.exp (-total * x)) (Ioi t) :=
      integrableOn_exp_mul_Ioi (a := -total) (by linarith) t
    simpa [IntegrableOn, mul_comm] using hExp.const_mul rate
  have hfIntegrable : Integrable f := by
    have hIci : IntegrableOn (fun x : ℝ => rate * Real.exp (-total * x))
        (Ici t) := by
      exact (integrableOn_Ici_iff_integrableOn_Ioi).2 hfIntegrableOn
    have hind : f = (Ici t).indicator
        (fun x : ℝ => rate * Real.exp (-total * x)) := by
      funext x
      by_cases htx : t ≤ x <;> simp [f, htx, mem_Ici]
    rw [hind]
    exact (integrable_indicator_iff measurableSet_Ici).2 hIci
  have hfNonneg : 0 ≤ᵐ[volume] f := by
    filter_upwards with x
    dsimp [f]
    split_ifs <;> positivity
  rw [show (fun x => if t ≤ x then
      ∏' i, expMeasure (otherRates i) (Ioi x) else 0) = q from by
        funext x
        exact hq_eq x]
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hpdf_meas hq]
  calc
    (∫⁻ x, ProbabilityTheory.gammaPDF 1 rate x * q x ∂volume) =
        ∫⁻ x, ENNReal.ofReal (f x) ∂volume := by
          apply lintegral_congr_ae
          exact Filter.Eventually.of_forall hprodPdf
    _ = ENNReal.ofReal (∫ x, f x ∂volume) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hfIntegrable hfNonneg]
    _ = ENNReal.ofReal (∫ x in Ioi t,
        rate * Real.exp (-total * x)) := by
          congr 1
          have hind : f = (Ici t).indicator
              (fun x : ℝ => rate * Real.exp (-total * x)) := by
            funext x
            by_cases htx : t ≤ x <;> simp [f, htx, mem_Ici]
          rw [hind, integral_indicator measurableSet_Ici,
            integral_Ici_eq_integral_Ioi]

/-- Joint tail formula for a distinguished winner index. The total rate is
written as the distinguished rate plus the sum over the explicitly
reindexed remaining clocks. -/
theorem countable_clock_winner_joint_formula_reindexed
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ V z ω ∧ ∀ j, j ≠ z → V z ω < V j ω} =
      ENNReal.ofReal (Real.exp
        (-(rates z + ∑' n, rates ((skipIndexEquiv z n).1)) * t) *
        (rates z / (rates z + ∑' n, rates ((skipIndexEquiv z n).1)))) := by
  let e := skipIndexEquiv z
  let otherRates : ℕ → ℝ := fun n => rates (e n).1
  have hOtherSummable : Summable otherRates := by
    have hSub : Summable (fun j : {i : ℕ // i ≠ z} => rates j.1) :=
      hRatesSummable.subtype (fun i => i ≠ z)
    exact e.summable_iff.mpr hSub
  have hProb := countable_clock_winner_event_eq_reindexed_section_lintegral
    P rates V hRates hLaw hMeas hIndep z t
  rw [hProb]
  rw [countable_exponential_section_lintegral_eq_ofReal
    (rates z) otherRates t (hRates z) (fun n => hRates (e n).1)
    hOtherSummable ht]
  have hIntegral :
      (∫ x in Ioi t,
        rates z * Real.exp (-(rates z + ∑' n, otherRates n) * x)) =
      (∫ x in Ioi t,
        rates z * Real.exp (-rates z * x) *
          (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * x))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change rates z * Real.exp (-(rates z + ∑' n, otherRates n) * x) =
      rates z * Real.exp (-rates z * x) *
        (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * x))
    have hx0 : 0 ≤ x := le_trans ht (le_of_lt hx)
    rw [countable_exponential_tail_product otherRates x
      (fun n => (hRates (e n).1).le) hOtherSummable hx0]
    rw [show -(rates z + ∑' n, otherRates n) * x =
      (-rates z * x) + (-(∑' n, otherRates n) * x) by ring]
    calc
      rates z * Real.exp
          (-rates z * x + (-(∑' n, otherRates n) * x)) =
        rates z * (Real.exp (-rates z * x) *
          Real.exp (-(∑' n, otherRates n) * x)) := by rw [Real.exp_add]
      _ = rates z * Real.exp (-rates z * x) *
          Real.exp (-(∑' n, otherRates n) * x) := by ring
  have hEval := countable_exponential_section_integral
    (rates z) otherRates t (hRates z)
    (fun n => (hRates (e n).1).le) hOtherSummable ht
  calc
    ENNReal.ofReal (∫ x in Ioi t,
        rates z * Real.exp (-(rates z + ∑' n, otherRates n) * x)) =
      ENNReal.ofReal (∫ x in Ioi t,
        rates z * Real.exp (-rates z * x) *
          (⨅ n, ∏ i ∈ Finset.range n, Real.exp (-otherRates i * x))) :=
            congrArg ENNReal.ofReal hIntegral
    _ = ENNReal.ofReal (Real.exp
        (-(rates z + ∑' n, otherRates n) * t) *
        (rates z / (rates z + ∑' n, otherRates n))) :=
          congrArg ENNReal.ofReal hEval

/-- The reindexed total rate is the sum of the full rate family. -/
theorem skip_index_rate_sum_identity
    (rates : ℕ → ℝ) (hSummable : Summable rates) (z : ℕ) :
    rates z + ∑' n, rates ((skipIndexEquiv z n).1) = ∑' i, rates i := by
  let e := skipIndexEquiv z
  let other : Set ℕ := {i | i ≠ z}
  let rest : ℕ → ℝ := other.indicator rates
  have hRestSummable : Summable rest := hSummable.indicator other
  have hSingleSummable : Summable (fun i : ℕ => if i = z then rates z else 0) := by
    apply summable_of_ne_finset_zero (s := {z})
    intro i hi
    simp [Finset.mem_singleton] at hi
    simp [hi]
  have hPointwise (i : ℕ) :
      rates i = (if i = z then rates z else 0) + rest i := by
    by_cases hi : i = z <;> simp [rest, other, hi]
  have hRestSum : ∑' n, rates (e n).1 = ∑' i, rest i := by
    calc
      ∑' n, rates (e n).1 = ∑' j : {i : ℕ // i ≠ z}, rates j.1 :=
        e.tsum_eq (fun j : {i : ℕ // i ≠ z} => rates j.1)
      _ = ∑' i, rest i := by
        change (∑' j : other, rates j.1) = ∑' i, rest i
        rw [tsum_subtype other rates]
  calc
    rates z + ∑' n, rates (e n).1 = rates z + ∑' i, rest i := by
      rw [hRestSum]
    _ = (∑' i, (if i = z then rates z else 0)) + ∑' i, rest i := by
      rw [tsum_ite_eq]
    _ = ∑' i, ((if i = z then rates z else 0) + rest i) := by
      symm
      exact hSingleSummable.tsum_add hRestSummable
    _ = ∑' i, rates i := by
      congr 1
      funext i
      exact (hPointwise i).symm

/-- Joint tail formula with the total rate written as the sum over all
indices, as in the source statement. -/
theorem countable_clock_winner_joint_formula
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i) (hRatesSummable : Summable rates)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i)) (hIndep : iIndepFun V P)
    (z : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    P {ω | t ≤ V z ω ∧ ∀ j, j ≠ z → V z ω < V j ω} =
      ENNReal.ofReal (Real.exp (-(∑' i, rates i) * t) *
        (rates z / ∑' i, rates i)) := by
  rw [countable_clock_winner_joint_formula_reindexed P rates V hRates
    hRatesSummable hLaw hMeas hIndep z t ht]
  rw [skip_index_rate_sum_identity rates hRatesSummable z]

end ProSto.Poisson
