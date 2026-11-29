import ProSto.Poisson.NonExplosionLaplaceMonotoneLimit
import ProSto.Poisson.CountableExponentialClockSectionEvaluation
import ProSto.Poisson.ExponentialClockDivergenceProbability
import Mathlib.Analysis.Complex.Exponential

/-!
# The zero-parameter limit in the non-explosion criterion

Source: `ch-poisson.tex:1534–1542`. This file proves the pointwise limit of
the Laplace weight at a fixed extended time, its integral limit by monotone
convergence, and the pointwise rate-product limit to the indicator that the
reciprocal-rate series is summable. Integrating the product limit and
connecting the two integrals through the clock model remain separate steps.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Poisson

open Classical

/-- The infinite product on the right side of the source non-explosion
Laplace formula, represented by Mathlib's ENNReal `tprod`. -/
noncomputable def nonExplosionRateLaplaceProduct
    (θ : ℝ) (rate : ℕ → ℝ) : ℝ≥0∞ :=
  ∏' i, ENNReal.ofReal ((1 + θ / rate i)⁻¹)

/-- The source sequence `θₙ = 1/(n+1)` decreases to zero. -/
theorem nonExplosionLaplaceParameter_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹)
      Filter.atTop (nhds 0) := by
  have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1)
      Filter.atTop Filter.atTop := by
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp hden

/-- At a fixed finite explosion time the Laplace weight tends to one as the
parameter decreases to zero; at infinite time it is constantly zero. -/
theorem nonExplosionLaplaceWeight_zeroParameter_limit
    (t : ℝ≥0∞) :
    Filter.Tendsto
      (fun n : ℕ => nonExplosionLaplaceWeight
        (((n : ℝ) + 1)⁻¹) t)
      Filter.atTop (nhds (if t = ∞ then 0 else 1)) := by
  by_cases ht : t = ∞
  · simp [nonExplosionLaplaceWeight, ht]
  · have hθ := nonExplosionLaplaceParameter_tendsto_zero
    have hArg : Filter.Tendsto
        (fun n : ℕ => -(((n : ℝ) + 1)⁻¹) * t.toReal)
        Filter.atTop (nhds 0) := by
      simpa using hθ.neg.mul_const t.toReal
    have hExp : Filter.Tendsto
        (fun n : ℕ => Real.exp (-(((n : ℝ) + 1)⁻¹) * t.toReal))
        Filter.atTop (nhds 1) := by
      have h := Real.continuous_exp.continuousAt.tendsto.comp hArg
      convert h using 1 <;> simp [Function.comp_def, Real.exp_zero]
    have hOfReal : Filter.Tendsto
        (fun n : ℕ => ENNReal.ofReal
          (Real.exp (-(((n : ℝ) + 1)⁻¹) * t.toReal)))
        Filter.atTop (nhds 1) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp
      convert h using 1 <;> simp [Function.comp_def, ENNReal.ofReal_one]
    have hEventually : (fun n : ℕ => nonExplosionLaplaceWeight
        (((n : ℝ) + 1)⁻¹) t) =ᶠ[Filter.atTop]
        fun n => ENNReal.ofReal
          (Real.exp (-(((n : ℝ) + 1)⁻¹) * t.toReal)) := by
      filter_upwards with n
      simp [nonExplosionLaplaceWeight, ht]
    simpa [ht] using hOfReal.congr' hEventually.symm

/-- Monotone convergence for the source Laplace weights as the parameter
decreases to zero. The limit integral is the probability mass of finite
times. -/
theorem nonExplosionLaplaceWeight_lintegral_zeroParameter_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ≥0∞) (hT : Measurable T) :
    Filter.Tendsto
      (fun n : ℕ => ∫⁻ ω, nonExplosionLaplaceWeight
        (((n : ℝ) + 1)⁻¹) (T ω) ∂μ)
      Filter.atTop
      (nhds (μ {ω | T ω ≠ ∞})) := by
  classical
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    nonExplosionLaplaceWeight (((n : ℝ) + 1)⁻¹) (T ω)
  let F : Ω → ℝ≥0∞ := ({ω | T ω ≠ ∞}).indicator fun _ => (1 : ℝ≥0∞)
  have hmeas : ∀ n, Measurable (f n) := by
    intro n
    have hfinite : Measurable (fun ω : Ω =>
        ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹) * (T ω).toReal))) := by
      exact ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul (ENNReal.measurable_toReal.comp hT)
    have htop : MeasurableSet {ω : Ω | T ω = ∞} :=
      (measurableSet_singleton ∞).preimage hT
    change Measurable (fun ω => if T ω = ∞ then 0 else
      ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹) * (T ω).toReal)))
    exact Measurable.ite htop measurable_const hfinite
  have hmono : ∀ ω, Monotone (fun n => f n ω) := by
    intro ω m n hmn
    have hparam : (((n : ℝ) + 1)⁻¹) ≤ (((m : ℝ) + 1)⁻¹) := by
      have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have hmpos : 0 < (m : ℝ) + 1 := by positivity
      have hnpos : 0 < (n : ℝ) + 1 := by positivity
      simpa [one_div] using one_div_le_one_div_of_le hmpos hden
    by_cases htop : T ω = ∞
    · simp [f, nonExplosionLaplaceWeight, htop]
    · simp only [f, nonExplosionLaplaceWeight, ite_eq_right htop]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have htime : 0 ≤ (T ω).toReal := ENNReal.toReal_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hparam) htime]
  have hpoint : ∀ ω, Filter.Tendsto (fun n => f n ω) Filter.atTop (nhds (F ω)) := by
    intro ω
    have h := nonExplosionLaplaceWeight_zeroParameter_limit (T ω)
    by_cases htop : T ω = ∞ <;>
      simpa [f, F, Set.indicator, htop] using h
  have hlimit := lintegral_tendsto_of_tendsto_of_monotone
    (μ := μ) (f := f) (F := F)
    (fun n => (hmeas n).aemeasurable)
    (Filter.Eventually.of_forall hmono)
    (Filter.Eventually.of_forall hpoint)
  have hF : ∫⁻ ω, F ω ∂μ = μ {ω | T ω ≠ ∞} := by
    change ∫⁻ ω, ({ω | T ω ≠ ∞}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ = _
    have hset : {ω | T ω ≠ ∞} = (T ⁻¹' ({∞} : Set ℝ≥0∞))ᶜ := by
      ext ω
      simp
    rw [hset, lintegral_indicator_const ((measurableSet_singleton ∞).preimage hT).compl]
    simp
  simpa [f, hF] using hlimit

/-- If the reciprocal-rate series converges, the source's infinite product
increases to one as the Laplace parameter decreases to zero. The lower bound
is the exponential product evaluated by the preceding section-integral
lemma; the upper bound is one factor by factor. -/
theorem nonExplosionRateLaplaceProduct_tendsto_one_of_summable
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 < rate i)
    (hsummable : Summable (fun i => 1 / rate i)) :
    Filter.Tendsto
      (fun n : ℕ => nonExplosionRateLaplaceProduct
        (((n : ℝ) + 1)⁻¹) rate)
      Filter.atTop (nhds 1) := by
  let a : ℕ → ℝ := fun i => 1 / rate i
  have ha : ∀ i, 0 ≤ a i := fun i => le_of_lt (one_div_pos.mpr (hrate i))
  have hsum : Summable a := by simpa [a] using hsummable
  have hθ := nonExplosionLaplaceParameter_tendsto_zero
  have hlim : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal
        (Real.exp (-(∑' i, a i) * (((n : ℝ) + 1)⁻¹))))
      Filter.atTop (nhds 1) := by
    have harg : Filter.Tendsto
        (fun n : ℕ => -(∑' i, a i) * (((n : ℝ) + 1)⁻¹))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hθ).neg
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp harg
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
    convert hof using 1 <;> simp [Function.comp_def, Real.exp_zero, ENNReal.ofReal_one]
  have hlower (n : ℕ) :
      ENNReal.ofReal (Real.exp (-(∑' i, a i) * (((n : ℝ) + 1)⁻¹))) ≤
        nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) rate := by
    let θ : ℝ := (((n : ℝ) + 1)⁻¹)
    have hθpos : 0 < θ := by positivity
    have hfactor (i : ℕ) :
        ENNReal.ofReal (Real.exp (-a i * θ)) ≤
          ENNReal.ofReal ((1 + θ / rate i)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      have hx : 0 ≤ θ * a i := mul_nonneg hθpos.le (ha i)
      have hbase : 1 + θ * a i ≤ Real.exp (θ * a i) := by
        simpa [add_comm] using Real.add_one_le_exp (θ * a i)
      have hdenpos : 0 < 1 + θ * a i := by linarith
      have hinv : (Real.exp (θ * a i))⁻¹ ≤ (1 + θ * a i)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) hdenpos).2 hbase
      have hfactor_eq : (1 + θ / rate i)⁻¹ = (1 + θ * a i)⁻¹ := by
        simp [a, div_eq_mul_inv]
      have harg : -a i * θ = -(θ * a i) := by ring
      rw [harg, Real.exp_neg, hfactor_eq]
      exact hinv
    have hleft_le_one : ∀ i, ENNReal.ofReal (Real.exp (-a i * θ)) ≤ 1 := by
      intro i
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.exp_le_one_iff]
      nlinarith [mul_nonneg (ha i) hθpos.le]
    have hright_le_one : ∀ i,
        ENNReal.ofReal ((1 + θ / rate i)⁻¹) ≤ 1 := by
      intro i
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hx : 0 < θ / rate i := div_pos hθpos (hrate i)
      have hbase : 1 ≤ 1 + θ / rate i := by linarith
      exact inv_le_one_of_one_le₀ hbase
    have hExpProduct := exponential_tail_tprod_eq_ofReal a θ ha hsum hθpos.le
    have hProductCompare :
        (∏' i, ENNReal.ofReal (Real.exp (-a i * θ))) ≤
          ∏' i, ENNReal.ofReal ((1 + θ / rate i)⁻¹) := by
      rw [ENNReal.tprod_eq_iInf_prod hleft_le_one,
        ENNReal.tprod_eq_iInf_prod hright_le_one]
      refine le_iInf fun s => ?_
      calc
        (⨅ s : Finset ℕ,
            ∏ i ∈ s, ENNReal.ofReal (Real.exp (-a i * θ))) ≤
            ∏ i ∈ s, ENNReal.ofReal (Real.exp (-a i * θ)) :=
          iInf_le_of_le s le_rfl
        _ ≤ ∏ i ∈ s, ENNReal.ofReal ((1 + θ / rate i)⁻¹) :=
          Finset.prod_le_prod fun i hi => hfactor i
    calc
      ENNReal.ofReal (Real.exp (-(∑' i, a i) * θ)) =
          ∏' i, ENNReal.ofReal (Real.exp (-a i * θ)) := hExpProduct.symm
      _ ≤ ∏' i, ENNReal.ofReal ((1 + θ / rate i)⁻¹) := hProductCompare
      _ = nonExplosionRateLaplaceProduct θ rate := rfl
  have hupper (n : ℕ) :
      nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) rate ≤ 1 := by
    let θ : ℝ := (((n : ℝ) + 1)⁻¹)
    have hθpos : 0 < θ := by positivity
    have hfactor (i : ℕ) : ENNReal.ofReal ((1 + θ / rate i)⁻¹) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hx : 0 ≤ θ / rate i := (div_pos hθpos (hrate i)).le
      exact inv_le_one_of_one_le₀ (by linarith)
    unfold nonExplosionRateLaplaceProduct
    rw [ENNReal.tprod_eq_iInf_prod hfactor]
    calc
      (⨅ s : Finset ℕ, ∏ i ∈ s, ENNReal.ofReal ((1 + θ / rate i)⁻¹)) ≤
          ∏ i ∈ (∅ : Finset ℕ), ENNReal.ofReal ((1 + θ / rate i)⁻¹) :=
        iInf_le_of_le ∅ le_rfl
      _ = 1 := by simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlower hupper

/-- If the reciprocal-rate series diverges, then for every fixed positive
Laplace parameter the infinite product in the source formula is zero. This
uses the course's finite product/sum comparison, applied to
`aₙ = θ / rateₙ`. -/
theorem nonExplosionRateLaplaceProduct_eq_zero_of_nonsummable
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 < rate i)
    (θ : ℝ) (hθ : 0 < θ)
    (hdiv : ¬ Summable (fun i => 1 / rate i)) :
    nonExplosionRateLaplaceProduct θ rate = 0 := by
  let adjustedRate : ℕ → ℝ := fun i => rate i / θ
  have hadjustedPos : ∀ i, 0 < adjustedRate i := fun i => div_pos (hrate i) hθ
  have hscaled : ¬ Summable (fun i => 1 / adjustedRate i) := by
    intro hs
    have heq : (fun i => 1 / adjustedRate i) =
        fun i => θ * (1 / rate i) := by
      funext i
      dsimp [adjustedRate]
      field_simp
    have hθsum : Summable (fun i => θ * (1 / rate i)) := by
      simpa only [← heq] using hs
    have hsum : Summable (fun i => 1 / rate i) :=
      (summable_mul_left_iff hθ.ne').mp hθsum
    exact hdiv hsum
  have hpartial := reciprocal_laplace_partial_product_tendsto_zero
    adjustedRate hadjustedPos hscaled
  have hfactor (i : ℕ) :
      adjustedRate i / (1 + adjustedRate i) = (1 + θ / rate i)⁻¹ := by
    dsimp [adjustedRate]
    field_simp [ne_of_gt hθ, ne_of_gt (hrate i)]
    <;> ring
  have hreal : Filter.Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range n, (1 + θ / rate i)⁻¹)
      Filter.atTop (nhds 0) := by
    have heq : (fun n : ℕ =>
        ∏ i ∈ Finset.range n, (1 + θ / rate i)⁻¹) =
      fun n => ∏ i ∈ Finset.range n, adjustedRate i / (1 + adjustedRate i) := by
      funext n
      apply Finset.prod_congr rfl
      intro i hi
      exact (hfactor i).symm
    rw [heq]
    exact hpartial
  have hFactorLeOne (i : ℕ) : ENNReal.ofReal ((1 + θ / rate i)⁻¹) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hquot : 0 < θ / rate i := div_pos hθ (hrate i)
    have hbase : 1 ≤ 1 + θ / rate i := by linarith
    exact inv_le_one_of_one_le₀ hbase
  have hENNRealLimit : Filter.Tendsto
      (fun n : ℕ => ∏ i ∈ Finset.range n,
        ENNReal.ofReal ((1 + θ / rate i)⁻¹))
      Filter.atTop (nhds 0) := by
    have hfinite (n : ℕ) :
        (∏ i ∈ Finset.range n, ENNReal.ofReal ((1 + θ / rate i)⁻¹)) =
          ENNReal.ofReal (∏ i ∈ Finset.range n, (1 + θ / rate i)⁻¹) := by
      rw [ENNReal.ofReal_prod_of_nonneg]
      intro i hi
      have hquot : 0 < θ / rate i := div_pos hθ (hrate i)
      exact inv_nonneg.mpr (by linarith)
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    convert h using 1 <;> simp [Function.comp_def, hfinite, ENNReal.ofReal_zero]
  have hInf :
      (⨅ s : Finset ℕ, ∏ i ∈ s, ENNReal.ofReal ((1 + θ / rate i)⁻¹)) = 0 := by
    apply le_antisymm
    · apply ge_of_tendsto hENNRealLimit
      filter_upwards with n
      exact iInf_le_of_le (Finset.range n) le_rfl
    · exact bot_le
  unfold nonExplosionRateLaplaceProduct
  rw [ENNReal.tprod_eq_iInf_prod hFactorLeOne, hInf]

/-- As the Laplace parameter decreases to zero, the source's infinite product
converges to the indicator that the reciprocal-rate series is summable. This
is the pointwise indicator step in the final probability calculation of
`nonexpl`. -/
theorem nonExplosionRateLaplaceProduct_zeroParameter_limit
    (rate : ℕ → ℝ) (hrate : ∀ i, 0 < rate i) :
    Filter.Tendsto
      (fun n : ℕ => nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) rate)
      Filter.atTop
      (nhds (if Summable (fun i => 1 / rate i) then 1 else 0)) := by
  classical
  by_cases hsum : Summable (fun i => 1 / rate i)
  · have hsumInv : Summable (fun i => (rate i)⁻¹) := by
      simpa [one_div] using hsum
    simpa [hsumInv] using
      nonExplosionRateLaplaceProduct_tendsto_one_of_summable rate hrate hsum
  · have hzero (n : ℕ) :
        nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) rate = 0 :=
      nonExplosionRateLaplaceProduct_eq_zero_of_nonsummable rate hrate
        (((n : ℝ) + 1)⁻¹) (by positivity) hsum
    have hdivInv : ¬ Summable (fun i => (rate i)⁻¹) := by
      simpa [one_div] using hsum
    have heq : (fun n : ℕ =>
        nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) rate) = fun _ => (0 : ℝ≥0∞) :=
      funext hzero
    rw [heq]
    simpa [hdivInv]

end ProSto.Poisson
