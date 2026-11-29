import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.HasLaw
import ProSto.Poisson.ExponentialMeasureMemoryless
import ProSto.Poisson.ExponentialFiniteExpectation

set_option linter.style.haveILetI false

/-!
# Two competing exponential clocks

Source: `ch-poisson.tex`, Lemma `exp-compet`, statement and proof lines
1826–1865. The finite case proves the law of the minimum from independent
survival tails and computes the first-clock winning probability by the
source's density-times-survival integral. It also proves that ties have
probability zero. The more general countable-family conclusion, including
almost-sure attainment at a unique index and independence of the winning
index from the minimum, remains outside this module.
-/

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

private theorem expMeasure_tail_all_real (rate : ℝ) (hrate : 0 < rate) (t : ℝ) :
    ProbabilityTheory.expMeasure rate (Ioi t) =
      if 0 ≤ t then ENNReal.ofReal (Real.exp (-rate * t)) else 1 := by
  by_cases ht : 0 ≤ t
  · simp [ht, ExponentialMeasureMemoryless.expMeasure_tail_formula rate hrate t ht]
  · have ht' : t < 0 := lt_of_not_ge ht
    letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
    have hcdf : ProbabilityTheory.expMeasure rate (Iic t) = 0 := by
      rw [← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.expMeasure rate) t,
        ProbabilityTheory.cdf_expMeasure_eq hrate t]
      simp [ht]
    have hcompl : Ioi t = (Iic t)ᶜ := by
      ext x
      simp only [mem_Ioi, mem_compl_iff, mem_Iic]
      constructor <;> intro h <;> linarith
    rw [hcompl, measure_compl measurableSet_Iic
      (measure_ne_top (ProbabilityTheory.expMeasure rate) (Iic t)), measure_univ,
      hcdf]
    simp [ht]

/-- The law of the minimum of two independent exponential clocks. Its proof
uses the source's survival-tail product calculation and measure extensionality
on half-lines. -/
theorem hasLaw_min_of_independent_exponential
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (rateU rateV : ℝ)
    (hU : HasLaw U (ProbabilityTheory.expMeasure rateU) μ)
    (hV : HasLaw V (ProbabilityTheory.expMeasure rateV) μ)
    (hIndep : U ⟂ᵢ[μ] V) (hRateU : 0 < rateU) (hRateV : 0 < rateV) :
    HasLaw (fun ω => min (U ω) (V ω))
      (ProbabilityTheory.expMeasure (rateU + rateV)) μ := by
  let ν : Measure ℝ := μ.map (fun ω => min (U ω) (V ω))
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure (rateU + rateV)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith)
  have hνfinite : IsFiniteMeasure ν := by
    change IsFiniteMeasure (μ.map (fun ω => min (U ω) (V ω)))
    rw [Measure.isFiniteMeasure_map_iff (by fun_prop)]
    infer_instance
  have htail (t : ℝ) : ν (Ioi t) =
      ProbabilityTheory.expMeasure (rateU + rateV) (Ioi t) := by
    let A : Set Ω := U ⁻¹' Ioi t
    let B : Set Ω := V ⁻¹' Ioi t
    have hmin : {ω | t < min (U ω) (V ω)} = A ∩ B := by
      ext ω
      simp [A, B, lt_min_iff]
    have hAB : μ (A ∩ B) = μ A * μ B := by
      simpa [A, B] using hIndep.measure_inter_preimage_eq_mul (Ioi t) (Ioi t)
        measurableSet_Ioi measurableSet_Ioi
    have hA : μ A = ProbabilityTheory.expMeasure rateU (Ioi t) :=
      hU.measure_eq measurableSet_Ioi
    have hB : μ B = ProbabilityTheory.expMeasure rateV (Ioi t) :=
      hV.measure_eq measurableSet_Ioi
    change (μ.map (fun ω => min (U ω) (V ω))) (Ioi t) = _
    rw [Measure.map_apply_of_aemeasurable (hU.aemeasurable.min hV.aemeasurable)
      measurableSet_Ioi]
    have hpre : (fun ω => min (U ω) (V ω)) ⁻¹' Ioi t =
        {ω | t < min (U ω) (V ω)} := by
      ext ω
      simp
    rw [hpre, hmin,
      hAB, hA, hB, expMeasure_tail_all_real rateU hRateU,
      expMeasure_tail_all_real rateV hRateV,
      expMeasure_tail_all_real (rateU + rateV) (by linarith)]
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      have hprod := Real.exp_pos (-rateU * t)
      have hprod' := Real.exp_pos (-rateV * t)
      have hmul : Real.exp (-rateU * t) * Real.exp (-rateV * t) =
          Real.exp (-(rateU + rateV) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg (-rateU * t)), hmul]
    · simp [ht]
  have hmap : ν = ProbabilityTheory.expMeasure (rateU + rateV) := by
    apply Measure.ext_of_Iic
    intro t
    have hcomplement : Iic t = (Ioi t)ᶜ := by
      ext x
      simp only [mem_Iic, mem_compl_iff, mem_Ioi]
      constructor <;> intro h <;> linarith
    calc
      ν (Iic t) = ν Set.univ - ν (Ioi t) := by
        rw [hcomplement]
        exact measure_compl measurableSet_Ioi (measure_ne_top ν (Ioi t))
      _ = ProbabilityTheory.expMeasure (rateU + rateV) Set.univ -
          ProbabilityTheory.expMeasure (rateU + rateV) (Ioi t) := by
        rw [measure_univ, measure_univ, htail]
      _ = ProbabilityTheory.expMeasure (rateU + rateV) (Iic t) := by
        rw [hcomplement]
        symm
        exact measure_compl measurableSet_Ioi
          (measure_ne_top (ProbabilityTheory.expMeasure (rateU + rateV)) (Ioi t))
  exact ⟨hU.aemeasurable.min hV.aemeasurable, by
    change ν = ProbabilityTheory.expMeasure (rateU + rateV)
    exact hmap⟩

/-- The winning event for the first clock is expressed as the integral of the
second clock's survival tail against the first clock's law. This is the
measure-theoretic section-integration step displayed in the course proof. -/
theorem measure_first_clock_wins_eq_tail_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (rateU rateV : ℝ)
    (hU : HasLaw U (ProbabilityTheory.expMeasure rateU) μ)
    (hV : HasLaw V (ProbabilityTheory.expMeasure rateV) μ)
    (hIndep : U ⟂ᵢ[μ] V) :
    μ {ω | U ω < V ω} =
      ∫⁻ x, ProbabilityTheory.expMeasure rateV (Ioi x)
        ∂ProbabilityTheory.expMeasure rateU := by
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateU) :=
    hU.isFiniteMeasure_iff.mp inferInstance
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateV) :=
    hV.isFiniteMeasure_iff.mp inferInstance
  let S : Set (ℝ × ℝ) := {z | z.1 < z.2}
  have hpair : HasLaw (fun ω => (U ω, V ω))
      ((ProbabilityTheory.expMeasure rateU).prod
        (ProbabilityTheory.expMeasure rateV)) μ := hIndep.hasLaw_prod hU hV
  calc
    μ {ω | U ω < V ω} =
        ((ProbabilityTheory.expMeasure rateU).prod
          (ProbabilityTheory.expMeasure rateV)) S := by
            simpa [S] using hpair.measure_eq (measurableSet_lt measurable_fst measurable_snd)
    _ = ∫⁻ x, ProbabilityTheory.expMeasure rateV (Ioi x)
        ∂ProbabilityTheory.expMeasure rateU := by
          rw [Measure.prod_apply (measurableSet_lt measurable_fst measurable_snd)]
          apply lintegral_congr_ae
          filter_upwards with x
          rfl

/-- General Laplace transform of the exponential law, derived from its
shape-one Gamma density by the elementary exponential integral. -/
theorem integral_exp_neg_mul_expMeasure {rate θ : ℝ}
    (hrate : 0 < rate) (hθ : 0 < θ) :
    ∫ x : ℝ, Real.exp (-θ * x) ∂ProbabilityTheory.expMeasure rate =
      rate / (rate + θ) := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  have hpdf_meas : Measurable (ProbabilityTheory.gammaPDF 1 rate) := by
    change Measurable (fun x => ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 rate x))
    exact ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal 1 rate)
  have hpdf_lt_top : ∀ᵐ x ∂volume, ProbabilityTheory.gammaPDF 1 rate x < ∞ := by
    filter_upwards with x
    simp [ProbabilityTheory.gammaPDF]
  rw [integral_withDensity_eq_integral_toReal_smul hpdf_meas hpdf_lt_top]
  have hpdf (x : ℝ) : (ProbabilityTheory.gammaPDF 1 rate x).toReal =
      if 0 ≤ x then rate * Real.exp (-(rate * x)) else 0 := by
    by_cases hx : 0 ≤ x
    · rw [ProbabilityTheory.gammaPDF_of_nonneg hx]
      rw [ENNReal.toReal_ofReal (by positivity)]
      simp [hx, Real.Gamma_one]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [ProbabilityTheory.gammaPDF_of_neg hx']
      simp [hx]
  calc
    (∫ x, (ProbabilityTheory.gammaPDF 1 rate x).toReal • Real.exp (-θ * x) ∂volume) =
        ∫ x, Set.indicator (Ici 0)
          (fun x : ℝ => rate * Real.exp (-(rate + θ) * x)) x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpdf x]
      by_cases hx : 0 ≤ x
      · have hxmem : x ∈ Ici (0 : ℝ) := mem_Ici.mpr hx
        rw [ite_eq_left hx, Set.indicator_of_mem hxmem]
        simp only [smul_eq_mul]
        calc
          rate * Real.exp (-(rate * x)) * Real.exp (-θ * x) =
              rate * (Real.exp (-(rate * x)) * Real.exp (-θ * x)) := by ring
          _ = rate * Real.exp (-(rate * x) + -(x * θ)) := by
            rw [show -θ * x = -(x * θ) by ring_nf, ← Real.exp_add]
          _ = rate * Real.exp (-(rate + θ) * x) := by
            rw [show -(rate * x) + -(x * θ) = -(rate + θ) * x by ring_nf]
      · simp [hx]
    _ = ∫ x in Ici 0, rate * Real.exp (-(rate + θ) * x) ∂volume :=
      integral_indicator measurableSet_Ici
    _ = ∫ x in Ioi 0, rate * Real.exp (-(rate + θ) * x) ∂volume := by
      rw [integral_Ici_eq_integral_Ioi]
    _ = rate * ∫ x in Ioi 0, Real.exp (-(rate + θ) * x) ∂volume :=
      integral_const_mul _ _
    _ = rate * (1 / (rate + θ)) := by
      rw [integral_exp_mul_Ioi (by linarith : -(rate + θ) < 0) 0]
      simp [Real.exp_zero, div_eq_mul_inv]
      rw [show -θ + -rate = -(rate + θ) by ring]
      simp only [inv_neg]
      field_simp [ne_of_gt (show 0 < rate + θ by linarith)]
    _ = rate / (rate + θ) := by ring

/-- Evaluation of the strict first-clock winning event. The section integral
from the course is the Laplace transform of the second clock's survival tail. -/
theorem measure_first_clock_strictly_wins
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (rateU rateV : ℝ)
    (hU : HasLaw U (ProbabilityTheory.expMeasure rateU) μ)
    (hV : HasLaw V (ProbabilityTheory.expMeasure rateV) μ)
    (hIndep : U ⟂ᵢ[μ] V) (hRateU : 0 < rateU) (hRateV : 0 < rateV) :
    μ {ω | U ω < V ω} = ENNReal.ofReal (rateU / (rateU + rateV)) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rateU) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hRateU
  have hnonneg : 0 ≤ᵐ[ProbabilityTheory.expMeasure rateU] fun x : ℝ => x := by
    exact exponential_law_nonnegative_ae (ProbabilityTheory.expMeasure rateU)
      (fun x : ℝ => x) rateU HasLaw.id
  have htail : (fun x : ℝ => ProbabilityTheory.expMeasure rateV (Ioi x)) =ᵐ[
      ProbabilityTheory.expMeasure rateU]
      fun x => ENNReal.ofReal (Real.exp (-rateV * x)) := by
    filter_upwards [hnonneg] with x hx
    have hx' : 0 ≤ x := by simpa using hx
    simp [expMeasure_tail_all_real rateV hRateV x, hx']
  have hmeas : AEMeasurable (fun x : ℝ => Real.exp (-rateV * x))
      (ProbabilityTheory.expMeasure rateU) := by fun_prop
  have hbound : ∀ᵐ x ∂ProbabilityTheory.expMeasure rateU,
      ‖Real.exp (-rateV * x)‖ ≤ 1 := by
    filter_upwards [hnonneg] with x hx
    have hx' : 0 ≤ x := by simpa using hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hRateV.le hx']
  have hint : Integrable (fun x : ℝ => Real.exp (-rateV * x))
      (ProbabilityTheory.expMeasure rateU) := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    simpa using hx
  rw [measure_first_clock_wins_eq_tail_lintegral μ U V rateU rateV hU hV hIndep,
    lintegral_congr_ae htail]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_exp_neg_mul_expMeasure hRateU hRateV]
  · filter_upwards [hnonneg] with x hx
    positivity

private theorem expMeasure_singleton_zero (rate x : ℝ) :
    ProbabilityTheory.expMeasure rate {x} = 0 := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (measurableSet_singleton x)]
  simp

/-- Two independent exponential clocks tie with probability zero, as follows
from the section formula and the fact that the exponential measure has no
atoms. -/
theorem measure_independent_exponential_tie_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (rateU rateV : ℝ)
    (hU : HasLaw U (ProbabilityTheory.expMeasure rateU) μ)
    (hV : HasLaw V (ProbabilityTheory.expMeasure rateV) μ)
    (hIndep : U ⟂ᵢ[μ] V) : μ {ω | U ω = V ω} = 0 := by
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateU) :=
    hU.isFiniteMeasure_iff.mp inferInstance
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateV) :=
    hV.isFiniteMeasure_iff.mp inferInstance
  let S : Set (ℝ × ℝ) := {z | z.1 = z.2}
  have hpair : HasLaw (fun ω => (U ω, V ω))
      ((ProbabilityTheory.expMeasure rateU).prod
        (ProbabilityTheory.expMeasure rateV)) μ := hIndep.hasLaw_prod hU hV
  have hS : MeasurableSet S := by
    exact measurableSet_eq_fun measurable_fst measurable_snd
  have hpreTie : {ω | U ω = V ω} = (fun ω => (U ω, V ω)) ⁻¹' S := by
    ext ω
    simp [S]
  calc
    μ {ω | U ω = V ω} = μ ((fun ω => (U ω, V ω)) ⁻¹' S) := by rw [hpreTie]
    _ = ((ProbabilityTheory.expMeasure rateU).prod
        (ProbabilityTheory.expMeasure rateV)) S := hpair.measure_eq hS
    _ = ∫⁻ x, ProbabilityTheory.expMeasure rateV
        (Prod.mk x ⁻¹' S) ∂ProbabilityTheory.expMeasure rateU :=
      Measure.prod_apply hS
    _ = 0 := by
      apply (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).2
      filter_upwards with x
      rw [show Prod.mk x ⁻¹' S = {x} by
        ext y
        simp [S]]
      exact expMeasure_singleton_zero rateV x

/-- Exact event stated in the source: the first clock wins, with equality
included. The zero-tie lemma identifies this with the strict winner event. -/
theorem measure_min_eq_first_of_independent_exponential
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U V : Ω → ℝ) (rateU rateV : ℝ)
    (hU : HasLaw U (ProbabilityTheory.expMeasure rateU) μ)
    (hV : HasLaw V (ProbabilityTheory.expMeasure rateV) μ)
    (hIndep : U ⟂ᵢ[μ] V) (hRateU : 0 < rateU) (hRateV : 0 < rateV) :
    μ {ω | min (U ω) (V ω) = U ω} =
      ENNReal.ofReal (rateU / (rateU + rateV)) := by
  let Sle : Set (ℝ × ℝ) := {z | z.1 ≤ z.2}
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateU) :=
    hU.isFiniteMeasure_iff.mp inferInstance
  letI : IsFiniteMeasure (ProbabilityTheory.expMeasure rateV) :=
    hV.isFiniteMeasure_iff.mp inferInstance
  have hpair : HasLaw (fun ω => (U ω, V ω))
      ((ProbabilityTheory.expMeasure rateU).prod
        (ProbabilityTheory.expMeasure rateV)) μ := hIndep.hasLaw_prod hU hV
  have hSle : MeasurableSet Sle := by
    exact measurableSet_le measurable_fst measurable_snd
  have hpre : {ω | min (U ω) (V ω) = U ω} =
      (fun ω => (U ω, V ω)) ⁻¹' Sle := by
    ext ω
    simp [Sle]
  rw [hpre]
  calc
    μ ((fun ω => (U ω, V ω)) ⁻¹' Sle) =
        ((ProbabilityTheory.expMeasure rateU).prod
          (ProbabilityTheory.expMeasure rateV)) Sle := hpair.measure_eq hSle
    _ = ∫⁻ x, ProbabilityTheory.expMeasure rateV
        (Prod.mk x ⁻¹' Sle) ∂ProbabilityTheory.expMeasure rateU :=
      Measure.prod_apply hSle
    _ = ∫⁻ x, ProbabilityTheory.expMeasure rateV (Ici x)
        ∂ProbabilityTheory.expMeasure rateU := by
          apply lintegral_congr_ae
          filter_upwards with x
          congr 1
  have hsections : (fun x : ℝ => ProbabilityTheory.expMeasure rateV (Ici x)) =
      fun x => ProbabilityTheory.expMeasure rateV (Ioi x) := by
    funext x
    have hset : Ici x = Ioi x ∪ {x} := by
      ext y
      simp only [mem_Ici, mem_Ioi, mem_union, mem_singleton_iff]
      constructor
      · intro hy
        by_cases hxy : x < y
        · exact Or.inl hxy
        · right
          apply le_antisymm
          · exact le_of_not_gt hxy
          · exact hy
      · rintro (hxy | rfl) <;> linarith
    have hdisj : Disjoint (Ioi x) {x} := by
      rw [Set.disjoint_left]
      intro y hy hyx
      have hyx' : y = x := by simpa using hyx
      subst y
      exact (lt_irrefl x) hy
    rw [hset, measure_union hdisj (measurableSet_singleton x),
      expMeasure_singleton_zero]
    simp
  rw [hsections]
  rw [← measure_first_clock_wins_eq_tail_lintegral μ U V rateU rateV hU hV hIndep]
  exact measure_first_clock_strictly_wins μ U V rateU rateV hU hV hIndep hRateU hRateV

/-- The source's two-clock joint-tail integral. For rates `λ, μ > 0`, the
first clock has density `λ exp(-λs)` and the independent second clock survives
to `s` with probability `exp(-μs)`. -/
theorem competing_exponential_clock_joint_tail_integral
    (rateU rateV t : ℝ) (hU : 0 < rateU) (hV : 0 < rateV) :
    (∫ s in Ioi t, rateU * Real.exp (-rateU * s) * Real.exp (-rateV * s)) =
      Real.exp (-(rateU + rateV) * t) * (rateU / (rateU + rateV)) := by
  have hsum : 0 < rateU + rateV := by linarith
  have hcoef : -(rateU + rateV) < 0 := by linarith
  have hexp (s : ℝ) :
      Real.exp (-rateU * s) * Real.exp (-rateV * s) =
        Real.exp (-(rateU + rateV) * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (∫ s in Ioi t, rateU * Real.exp (-rateU * s) * Real.exp (-rateV * s)) =
        ∫ s in Ioi t, rateU * Real.exp (-(rateU + rateV) * s) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro s hs
          change rateU * Real.exp (-rateU * s) * Real.exp (-rateV * s) = _
          calc
            rateU * Real.exp (-rateU * s) * Real.exp (-rateV * s) =
                rateU * (Real.exp (-rateU * s) * Real.exp (-rateV * s)) := by ring
            _ = rateU * Real.exp (-(rateU + rateV) * s) := by rw [hexp]
    _ = rateU * ∫ s in Ioi t, Real.exp (-(rateU + rateV) * s) := by
          rw [integral_const_mul]
    _ = rateU * (Real.exp (-(rateU + rateV) * t) / (rateU + rateV)) := by
          rw [integral_exp_mul_Ioi hcoef t]
          congr 1
          field_simp
    _ = Real.exp (-(rateU + rateV) * t) * (rateU / (rateU + rateV)) := by ring

/-- At threshold zero, the source's joint-tail integral is the probability
ratio for the first clock to win. This is the analytic value used in the
finite two-clock specialization of `exp-compet`. -/
theorem competing_exponential_clock_winner_integral
    (rateU rateV : ℝ) (hU : 0 < rateU) (hV : 0 < rateV) :
    (∫ s in Ioi (0 : ℝ), rateU * Real.exp (-rateU * s) * Real.exp (-rateV * s)) =
      rateU / (rateU + rateV) := by
  simpa using competing_exponential_clock_joint_tail_integral rateU rateV 0 hU hV

end ProSto.Poisson
