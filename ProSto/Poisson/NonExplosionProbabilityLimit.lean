import ProSto.Poisson.NonExplosionLaplaceZeroParameter

/-!
# The zero-parameter probability conclusion in the non-explosion criterion

Source: `ch-poisson.tex:1534–1542`. This module takes the source's Laplace
identity as an explicit interface for each parameter `θₙ=1/(n+1)`. It then
uses monotone convergence on both sides and the pointwise limits proved in
`NonExplosionLaplaceZeroParameter` to identify the two probabilities.
Deriving the Laplace identity from the embedded-chain clock construction is a
separate preceding step.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Poisson

private theorem nonExplosionLaplaceParameter_antitone :
    Antitone (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) := by
  intro m n hmn
  have hden : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hmpos : 0 < (m : ℝ) + 1 := by positivity
  have hnpos : 0 < (n : ℝ) + 1 := by positivity
  simpa [one_div] using one_div_le_one_div_of_le hmpos hden

private theorem nonExplosionRateFactor_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (rate : Ω → ℝ) (hrate : Measurable rate)
    (hpositive : ∀ ω, 0 < rate ω) (θ : ℝ) :
    Measurable (fun ω => ENNReal.ofReal ((1 + θ / rate ω)⁻¹)) := by
  have hInv : Measurable (fun ω => (rate ω)⁻¹) := measurable_inv.comp hrate
  have hbase : Measurable (fun ω => 1 + θ * (rate ω)⁻¹) :=
    measurable_const.add (measurable_const.mul hInv)
  have hfactor : Measurable (fun ω => (1 + θ / rate ω)⁻¹) := by
    convert measurable_inv.comp hbase using 1 <;> ext ω <;> simp [div_eq_mul_inv]
  exact ENNReal.measurable_ofReal.comp hfactor

/-- Equality of the finite-parameter Laplace integrals implies the
non-explosion probability criterion after sending `θₙ=1/(n+1)` to zero. The
finite-parameter identity is kept as the exact interface to the preceding
conditional-history argument. -/
theorem nonExplosion_probability_eq_summableReciprocal_rates
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (rate : ℕ → Ω → ℝ)
    (hRateMeas : ∀ i, Measurable (rate i))
    (hRatePos : ∀ i ω, 0 < rate i ω)
    (hLaplaceIdentity : ∀ n : ℕ,
      ∫⁻ ω, nonExplosionLaplaceWeight (((n : ℝ) + 1)⁻¹) (T ω) ∂μ =
        ∫⁻ ω, nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹)
          (fun i => rate i ω) ∂μ) :
    μ {ω | T ω ≠ ∞} =
      μ {ω | Summable (fun i => 1 / rate i ω)} := by
  classical
  let product : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) (fun i => rate i ω)
  have hfactorMeas (n i : ℕ) :
      Measurable (fun ω => ENNReal.ofReal
        ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹)) :=
    nonExplosionRateFactor_measurable (rate i) (hRateMeas i)
      (fun ω => hRatePos i ω) (((n : ℝ) + 1)⁻¹)
  have hproductMeas (n : ℕ) : Measurable (product n) := by
    have hfactorBound (i : ℕ) (ω : Ω) :
        ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹) ≤ 1 :=
      (nonExplosionLaplaceFactor_le_one (((n : ℝ) + 1)⁻¹)
        (rate i ω) (by positivity) (hRatePos i ω)).2
    have hprodMeas (s : Finset ℕ) :
        Measurable (fun ω => ∏ i ∈ s,
          ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹)) :=
      Finset.measurable_prod s (fun i hi => hfactorMeas n i)
    have hInfMeas : Measurable (fun ω => ⨅ s : Finset ℕ, ∏ i ∈ s,
        ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹)) :=
      Measurable.iInf hprodMeas
    have hEq (ω : Ω) : product n ω = ⨅ s : Finset ℕ, ∏ i ∈ s,
        ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹) := by
      dsimp [product, nonExplosionRateLaplaceProduct]
      rw [ENNReal.tprod_eq_iInf_prod (fun i => hfactorBound i ω)]
    change ∀ s, MeasurableSet s → MeasurableSet ((product n) ⁻¹' s)
    intro s hs
    have hPreimage : (product n) ⁻¹' s =
        (fun ω => ⨅ t : Finset ℕ, ∏ i ∈ t,
          ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹)) ⁻¹' s := by
      ext ω
      exact Iff.of_eq (congrArg (fun x => x ∈ s) (hEq ω))
    rw [hPreimage]
    exact hInfMeas hs
  have hproductMono : ∀ ω, Monotone (fun n => product n ω) := by
    intro ω m n hmn
    have hθ : (((n : ℝ) + 1)⁻¹) ≤ (((m : ℝ) + 1)⁻¹) :=
      nonExplosionLaplaceParameter_antitone hmn
    have hFactorMono (i : ℕ) :
        ENNReal.ofReal ((1 + (((m : ℝ) + 1)⁻¹) / rate i ω)⁻¹) ≤
          ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹) := by
      apply ENNReal.ofReal_le_ofReal
      have hrate := hRatePos i ω
      have hdiv : (((n : ℝ) + 1)⁻¹) / rate i ω ≤
          (((m : ℝ) + 1)⁻¹) / rate i ω :=
        div_le_div_of_nonneg_right hθ hrate.le
      have hbaseN : 0 < 1 + (((n : ℝ) + 1)⁻¹) / rate i ω := by
        have hparam : 0 < (((n : ℝ) + 1)⁻¹) := by positivity
        have hquot : 0 < (((n : ℝ) + 1)⁻¹) / rate i ω := div_pos hparam hrate
        linarith
      have hbaseM : 0 < 1 + (((m : ℝ) + 1)⁻¹) / rate i ω := by
        have hparam : 0 < (((m : ℝ) + 1)⁻¹) := by positivity
        have hquot : 0 < (((m : ℝ) + 1)⁻¹) / rate i ω := div_pos hparam hrate
        linarith
      exact (inv_le_inv₀ hbaseM hbaseN).2 (by linarith)
    have hboundM (i : ℕ) :
        ENNReal.ofReal ((1 + (((m : ℝ) + 1)⁻¹) / rate i ω)⁻¹) ≤ 1 :=
      (nonExplosionLaplaceFactor_le_one (((m : ℝ) + 1)⁻¹)
        (rate i ω) (by positivity) (hRatePos i ω)).2
    have hboundN (i : ℕ) :
        ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹) ≤ 1 :=
      (nonExplosionLaplaceFactor_le_one (((n : ℝ) + 1)⁻¹)
        (rate i ω) (by positivity) (hRatePos i ω)).2
    change nonExplosionRateLaplaceProduct (((m : ℝ) + 1)⁻¹)
        (fun i => rate i ω) ≤
      nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹) (fun i => rate i ω)
    rw [nonExplosionRateLaplaceProduct, ENNReal.tprod_eq_iInf_prod hboundM,
      nonExplosionRateLaplaceProduct, ENNReal.tprod_eq_iInf_prod hboundN]
    refine le_iInf fun s => ?_
    calc
      (⨅ s : Finset ℕ, ∏ i ∈ s,
          ENNReal.ofReal ((1 + (((m : ℝ) + 1)⁻¹) / rate i ω)⁻¹)) ≤
          ∏ i ∈ s, ENNReal.ofReal ((1 + (((m : ℝ) + 1)⁻¹) / rate i ω)⁻¹) :=
        iInf_le_of_le s le_rfl
      _ ≤ ∏ i ∈ s,
          ENNReal.ofReal ((1 + (((n : ℝ) + 1)⁻¹) / rate i ω)⁻¹) :=
        Finset.prod_le_prod fun i hi => hFactorMono i
  have hProductPoint (ω : Ω) :
      Filter.Tendsto (fun n => product n ω) Filter.atTop
        (nhds (if Summable (fun i => 1 / rate i ω) then 1 else 0)) := by
    exact nonExplosionRateLaplaceProduct_zeroParameter_limit
      (fun i => rate i ω) (fun i => hRatePos i ω)
  have hProductIntegralLimit := lintegral_tendsto_of_tendsto_of_monotone
    (μ := μ) (f := product)
    (fun n => (hproductMeas n).aemeasurable)
    (Filter.Eventually.of_forall fun ω => hproductMono ω)
    (Filter.Eventually.of_forall hProductPoint)
  have hProductSupMeas : Measurable (fun ω => ⨆ n, product n ω) :=
    Measurable.iSup hproductMeas
  have hEventMeas : MeasurableSet {ω | Summable (fun i => 1 / rate i ω)} := by
    have hEventEq : {ω | Summable (fun i => 1 / rate i ω)} =
        (fun ω => ⨆ n, product n ω) ⁻¹' ({1} : Set ℝ≥0∞) := by
      ext ω
      have hLimit := tendsto_atTop_iSup (hproductMono ω)
      have hUnique := tendsto_nhds_unique hLimit (hProductPoint ω)
      change Summable (fun i => 1 / rate i ω) ↔ (⨆ n, product n ω) = 1
      rw [hUnique]
      by_cases hs : Summable (fun i => 1 / rate i ω) <;> simp [one_div, hs]
    rw [hEventEq]
    exact (measurableSet_singleton 1).preimage hProductSupMeas
  have hProductLimit :
      Filter.Tendsto (fun n => ∫⁻ ω, product n ω ∂μ) Filter.atTop
        (nhds (μ {ω | Summable (fun i => 1 / rate i ω)})) := by
    have hTarget : (fun ω => if Summable (fun i => 1 / rate i ω) then
        (1 : ℝ≥0∞) else 0) =
        ({ω | Summable (fun i => 1 / rate i ω)}).indicator fun _ => (1 : ℝ≥0∞) := by
      funext ω
      by_cases hs : Summable (fun i => 1 / rate i ω) <;>
        simp [Set.indicator, one_div, hs]
    have hIntegralTarget :
        (∫⁻ ω, if Summable (fun i => 1 / rate i ω) then
          (1 : ℝ≥0∞) else 0 ∂μ) = μ {ω | Summable (fun i => 1 / rate i ω)} := by
      rw [hTarget, lintegral_indicator_const hEventMeas]
      simp
    simpa only [hIntegralTarget] using hProductIntegralLimit
  have hTimeLimit := nonExplosionLaplaceWeight_lintegral_zeroParameter_limit μ T hT
  have hEqualIntegrals (n : ℕ) := hLaplaceIdentity n
  exact tendsto_nhds_unique
    (hTimeLimit.congr' (Filter.Eventually.of_forall hEqualIntegrals)) hProductLimit

end ProSto.Poisson
