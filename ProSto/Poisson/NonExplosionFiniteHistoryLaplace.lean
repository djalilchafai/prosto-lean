import Mathlib.Probability.Independence.Integration
import ProSto.Poisson.CompetingExponentialClockIntegral

/-!
# Finite-history Laplace transform of cumulative exponential holding times

Source: `ch-poisson.tex`, proof of `nonexpl`, lines 1515–1525. For a fixed
positive-probability history of the embedded chain, the holding times are
independent exponentials with the rates determined by that history. This file
computes the conditional transform by taking the product of the individual
Laplace transforms. A null history has no conditional probability law; our
conditional-history integral is explicitly set to zero there, and the formula
is asserted only on positive-probability histories.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Poisson

/-- Normalized restriction to a measurable event. -/
def finiteHistoryMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) : Measure Ω := (μ H)⁻¹ • μ.restrict H

/-- Conditional expectation on a finite-history atom, with value zero by
convention when the history has probability zero. -/
def finiteHistoryIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (H : Set Ω) (f : Ω → ℝ) : ℝ :=
  if μ H = 0 then 0 else ∫ ω, f ω ∂finiteHistoryMeasure μ H

@[simp] theorem finiteHistoryIntegral_eq_zero_of_null
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (H : Set Ω)
    (hH : μ H = 0) (f : Ω → ℝ) :
    finiteHistoryIntegral μ H f = 0 := by
  simp [finiteHistoryIntegral, hH]

private theorem finiteHistoryMeasure_isProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Set Ω) (hHm : MeasurableSet H) (hHp : μ H ≠ 0) :
    IsProbabilityMeasure (finiteHistoryMeasure μ H) := by
  refine ⟨?_⟩
  have hHtop : μ H ≠ ∞ := measure_ne_top μ H
  have hnorm : (μ H)⁻¹ * μ H = 1 := ENNReal.inv_mul_cancel hHp hHtop
  change finiteHistoryMeasure μ H Set.univ = 1
  simp [finiteHistoryMeasure, Measure.smul_apply, Measure.restrict_apply hHm,
    hnorm]

private theorem independent_exp_transform_partial_product_theta
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : ℕ → Ω → ℝ) (hU : ∀ k, AEMeasurable (U k) μ)
    (hIndep : iIndepFun U μ) (n : ℕ) (θ : ℝ) :
    ∫ ω, ∏ i ∈ Finset.range n, Real.exp (-θ * U i ω) ∂μ =
      ∏ i ∈ Finset.range n, ∫ ω, Real.exp (-θ * U i ω) ∂μ := by
  classical
  let F : ℕ → Ω → ℝ := fun i ω => Real.exp (-θ * U i ω)
  have hFmeas (i : ℕ) : AEMeasurable (F i) μ := by
    exact Real.measurable_exp.comp_aemeasurable
      ((measurable_const.mul measurable_id).comp_aemeasurable (hU i))
  have hFindep : iIndepFun F μ :=
    hIndep.comp (g := fun (_i : ℕ) (x : ℝ) => Real.exp (-θ * x))
      (fun _ => by fun_prop)
  have hfactor (k : ℕ) :
      ∫ ω, ∏ i ∈ Finset.range k, F i ω ∂μ =
        ∏ i ∈ Finset.range k, ∫ ω, F i ω ∂μ := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
        have hIndepProd := hFindep.indepFun_prod_range_succ₀ hFmeas k
        have hProdMeas : AEMeasurable (∏ i ∈ Finset.range k, F i) μ := by
          fun_prop
        calc
          ∫ ω, ∏ i ∈ Finset.range (k + 1), F i ω ∂μ =
              ∫ ω, (∏ i ∈ Finset.range k, F i ω) * F k ω ∂μ := by
                apply integral_congr_ae
                filter_upwards with ω
                simp [Finset.prod_range_succ]
          _ = (∫ ω, (∏ i ∈ Finset.range k, F i) ω ∂μ) *
                (∫ ω, F k ω ∂μ) := by
                  simpa only [Finset.prod_apply] using
                    hIndepProd.integral_fun_mul_eq_mul_integral
                      hProdMeas.aestronglyMeasurable
                      (hFmeas k).aestronglyMeasurable
          _ = (∏ i ∈ Finset.range k, ∫ ω, F i ω ∂μ) *
                ∫ ω, F k ω ∂μ := by
                  simpa only [Finset.prod_apply] using
                    congrArg (fun z => z * (∫ ω, F k ω ∂μ)) ih
          _ = ∏ i ∈ Finset.range (k + 1), ∫ ω, F i ω ∂μ := by
                rw [Finset.prod_range_succ]
  simpa [F] using hfactor n

/-- Conditional Laplace transform for the first `n+1` holding times on a
positive-probability history. The history determines the constant rates;
conditional independence and the exponential laws are explicit hypotheses.
This is the finite-history identity used before taking expectations in the
source proof. -/
theorem finite_history_explosion_laplace
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Set Ω) (hHm : MeasurableSet H) (hHp : μ H ≠ 0)
    (U : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hrate : ∀ k, 0 < rate k)
    (hLaw : ∀ k, HasLaw (U k) (expMeasure (rate k))
      (finiteHistoryMeasure μ H))
    (hIndep : iIndepFun U (finiteHistoryMeasure μ H)) (n : ℕ) :
    finiteHistoryIntegral μ H
      (fun ω => Real.exp (-θ * ∑ i ∈ Finset.range (n + 1), U i ω)) =
      ∏ i ∈ Finset.range (n + 1), rate i / (rate i + θ) := by
  let ν := finiteHistoryMeasure μ H
  letI : IsProbabilityMeasure ν := finiteHistoryMeasure_isProbability μ H hHm hHp
  have hUmeas (k : ℕ) : AEMeasurable (U k) ν := (hLaw k).aemeasurable
  have hLaplace (k : ℕ) :
      ∫ ω, Real.exp (-θ * U k ω) ∂ν = rate k / (rate k + θ) := by
    calc
      ∫ ω, Real.exp (-θ * U k ω) ∂ν =
          ∫ x, Real.exp (-θ * x) ∂expMeasure (rate k) :=
        (hLaw k).integral_comp (f := fun x : ℝ => Real.exp (-θ * x)) (by fun_prop)
      _ = rate k / (rate k + θ) :=
        integral_exp_neg_mul_expMeasure (hrate k) hθ
  have hprod := independent_exp_transform_partial_product_theta ν U hUmeas
    hIndep (n + 1) θ
  have hsum (ω : Ω) :
      Real.exp (-θ * ∑ i ∈ Finset.range (n + 1), U i ω) =
        ∏ i ∈ Finset.range (n + 1), Real.exp (-θ * U i ω) := by
    rw [show -θ * (∑ i ∈ Finset.range (n + 1), U i ω) =
      ∑ i ∈ Finset.range (n + 1), (-θ * U i ω) by rw [Finset.mul_sum]]
    rw [Real.exp_sum]
  have hIntegrand :
      (fun ω => Real.exp (-θ * ∑ i ∈ Finset.range (n + 1), U i ω)) =
        fun ω => ∏ i ∈ Finset.range (n + 1), Real.exp (-θ * U i ω) := by
    funext ω
    exact hsum ω
  rw [finiteHistoryIntegral, if_neg hHp]
  rw [hIntegrand, hprod]
  apply Finset.prod_congr rfl
  intro i hi
  exact hLaplace i

end ProSto.Poisson
