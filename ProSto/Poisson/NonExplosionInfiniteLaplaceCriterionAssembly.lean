import ProSto.Poisson.NonExplosionLaplaceMonotoneLimit
import ProSto.Poisson.NonExplosionProbabilityLimit
import ProSto.Poisson.NonExplosionClockHistoryLaws
import ProSto.Poisson.NonExplosionFiniteHistoryLaplace
import Mathlib.Probability.Distributions.Exponential

/-!
# Infinite-time non-explosion criterion from finite-prefix transforms

Source: `ch-poisson.tex:1528–1545`. This module assembles the audited
finite-prefix Laplace identities: monotone convergence identifies the
transform at the total holding time with the infimum of finite products; a
cofinality argument identifies that infimum with the countable product in the
text; and the audited zero-parameter limit then gives the probability
criterion. The finite-prefix identities remain an explicit interface here;
connecting them to the general embedded-chain clock construction is a
separate step.
-/

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Poisson

/-- The infinite source construction: an embedded path and an independent
state/occurrence-indexed array of exponential clocks. -/
abbrev nonExplosionInfiniteClockSpace (S : Type*) [MeasurableSpace S] :=
  (ℕ → S) × (S × ℕ → ℝ)

/-- Product law of a general embedded-path law and the source's independent
state-indexed exponential clock array. -/
noncomputable def nonExplosionInfiniteClockMeasure
    {S : Type*} [MeasurableSpace S]
    (pathLaw : Measure (ℕ → S)) (rate : S → ℝ) :
    Measure (nonExplosionInfiniteClockSpace S) :=
  pathLaw.prod (nonExplosionClockProductMeasure rate)

/-- Number of occurrences of the current state through step `k`, starting at
one, in the infinite embedded path. -/
noncomputable def nonExplosionInfiniteOccurrenceRank
    {S : Type*} (z : ℕ → S) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range (k + 1)).filter fun j => z j = z k).card

/-- Source clock coordinate for the wait after step `k`. -/
def nonExplosionInfiniteClockCoordinate
    {S : Type*} (z : ℕ → S) (k : ℕ) : S × ℕ :=
  (z k, nonExplosionInfiniteOccurrenceRank z k)

/-- Holding clock selected from the infinite state/occurrence array. -/
def nonExplosionInfiniteClockWait
    {S : Type*} [MeasurableSpace S]
    (ω : nonExplosionInfiniteClockSpace S) (k : ℕ) : ℝ :=
  ω.2 (nonExplosionInfiniteClockCoordinate ω.1 k)

/-- Nonnegative extended holding time represented by the selected real
exponential clock. Exponential laws put the selected clock in `[0,∞)` almost
surely; the finite-prefix identity below is kept as an explicit interface. -/
def nonExplosionInfiniteClockHolding
    {S : Type*} [MeasurableSpace S]
    (ω : nonExplosionInfiniteClockSpace S) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (nonExplosionInfiniteClockWait ω k)

/-- The decreasing infimum over the source prefixes `0,…,n` equals the
countable product, represented by the infimum over all finite subsets. -/
theorem nonExplosion_prefixProduct_iInf_eq_rateLaplaceProduct
    {Ω S : Type*} (θ : ℝ) (hθ : 0 < θ) (rate : S → ℝ)
    (Z : ℕ → Ω → S) (hrate : ∀ z, 0 < rate z) (ω : Ω) :
    (⨅ n, nonExplosionFiniteLaplaceProduct θ rate Z n ω) =
      nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) := by
  classical
  have hfactorBound (k : ℕ) :
      ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) ≤ 1 :=
    (nonExplosionLaplaceFactor_le_one θ (rate (Z k ω)) hθ
      (hrate (Z k ω))).2
  have hAllFinsets :
      (⨅ s : Finset ℕ, ∏ k ∈ s,
        ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹)) =
      ⨅ n, ∏ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) := by
    apply le_antisymm
    · refine le_iInf fun n => ?_
      exact iInf_le_of_le (Finset.range (n + 1)) (by simp)
    · refine le_iInf fun s => ?_
      by_cases hs : s.Nonempty
      · let n := s.max' hs
        have hsub : s ⊆ Finset.range (n + 1) := by
          intro k hk
          simp only [Finset.mem_range]
          exact Nat.lt_succ_of_le (Finset.le_max' s k hk)
        have hprod := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
          (fun k hk => by positivity)
          (fun k hk hnot => hfactorBound k)
        exact le_trans (iInf_le_of_le n le_rfl) hprod
      · have hsEmpty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        calc
          (⨅ n, ∏ k ∈ Finset.range (n + 1),
              ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹)) ≤
              ∏ k ∈ Finset.range (0 + 1),
                ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) :=
            iInf_le_of_le 0 le_rfl
          _ ≤ 1 := by
            exact Finset.prod_le_one (fun k hk => hfactorBound k)
  rw [nonExplosionRateLaplaceProduct, ENNReal.tprod_eq_iInf_prod hfactorBound]
  unfold nonExplosionFiniteLaplaceProduct
  exact hAllFinsets.symm

/-- Final source criterion from the finite-prefix transform identities.

`hFinitePrefix` is the expectation identity proved by conditioning on each
finite embedded-chain history and using the independent exponential clocks.
The theorem then carries those identities to the infinite time and applies
the source's decreasing-parameter limit. It is stated on a general probability
space so that a Markov-chain realization can be connected separately. -/
theorem nonExplosion_probability_eq_summableReciprocalRates_of_finitePrefix
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (holding : ℕ → Ω → ℝ≥0∞) (Z : ℕ → Ω → S)
    (rate : S → ℝ) (hRate : ∀ z, 0 < rate z)
    (hHoldingMeas : ∀ k, Measurable (holding k))
    (hZMeas : ∀ k, Measurable (Z k))
    (hRateMeas : Measurable rate)
    (hFinitePrefix : ∀ θ, 0 < θ → ∀ n,
      ∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionPartialTime holding n ω) ∂μ =
      ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ) :
    μ {ω | nonExplosionTotalTime holding ω ≠ ∞} =
      μ {ω | Summable (fun k => 1 / rate (Z k ω))} := by
  classical
  have hPartialMeas (n : ℕ) : Measurable (nonExplosionPartialTime holding n) := by
    unfold nonExplosionPartialTime
    exact Finset.measurable_sum (Finset.range (n + 1))
      (fun k hk => hHoldingMeas k)
  have hTotalMeas : Measurable (nonExplosionTotalTime holding) := by
    unfold nonExplosionTotalTime
    exact Measurable.iSup hPartialMeas
  have hWeightMeas (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
      Measurable (fun ω => nonExplosionLaplaceWeight θ
        (nonExplosionPartialTime holding n ω)) := by
    have hT := hPartialMeas n
    have hfinite : Measurable (fun ω : Ω => ENNReal.ofReal
        (Real.exp (-θ * (nonExplosionPartialTime holding n ω).toReal))) := by
      exact ENNReal.measurable_ofReal.comp <| Real.measurable_exp.comp <|
        measurable_const.mul (ENNReal.measurable_toReal.comp hT)
    have htop : MeasurableSet {ω : Ω |
        nonExplosionPartialTime holding n ω = ∞} :=
      (measurableSet_singleton ∞).preimage hT
    change Measurable (fun ω => if nonExplosionPartialTime holding n ω = ∞
      then 0 else ENNReal.ofReal
        (Real.exp (-θ * (nonExplosionPartialTime holding n ω).toReal)))
    exact Measurable.ite htop measurable_const hfinite
  have hFactorMeas (θ : ℝ) (n k : ℕ) :
      Measurable (fun ω => ENNReal.ofReal
        ((1 + θ / rate (Z k ω))⁻¹)) := by
    have hRatePath : Measurable (fun ω => rate (Z k ω)) :=
      hRateMeas.comp (hZMeas k)
    have hInv : Measurable (fun ω => (rate (Z k ω))⁻¹) :=
      measurable_inv.comp hRatePath
    have hBase : Measurable (fun ω => 1 + θ * (rate (Z k ω))⁻¹) :=
      measurable_const.add (measurable_const.mul hInv)
    have hRealFactor : Measurable (fun ω => (1 + θ / rate (Z k ω))⁻¹) := by
      convert measurable_inv.comp hBase using 1 <;> ext ω <;> simp [div_eq_mul_inv]
    exact ENNReal.measurable_ofReal.comp hRealFactor
  -- The finite product is measurable by finite multiplication of the factors.
  have hProductMeas' (θ : ℝ) (n : ℕ) :
      Measurable (nonExplosionFiniteLaplaceProduct θ rate Z n) := by
    unfold nonExplosionFiniteLaplaceProduct
    apply Finset.measurable_prod
    intro k hk
    exact hFactorMeas θ n k
  have hFiniteExpectation (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
      ∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionPartialTime holding n ω) ∂μ =
      ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ :=
    hFinitePrefix θ hθ n
  have hTransform (θ : ℝ) (hθ : 0 < θ) :
      ∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionTotalTime holding ω) ∂μ =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ
        (fun k => rate (Z k ω)) ∂μ := by
    have hlimit := nonExplosion_laplaceTransform_of_holdingTimeSums
      μ θ hθ rate Z holding hRate
      (hWeightMeas θ hθ) (hProductMeas' θ)
      (hFiniteExpectation θ hθ)
    calc
      _ = ∫⁻ ω, ⨅ n, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂μ := hlimit
      _ = ∫⁻ ω, nonExplosionRateLaplaceProduct θ
          (fun k => rate (Z k ω)) ∂μ := by
        apply lintegral_congr
        intro ω
        exact nonExplosion_prefixProduct_iInf_eq_rateLaplaceProduct
          θ hθ rate Z hRate ω
  have hLaplaceIdentity (n : ℕ) :
      ∫⁻ ω, nonExplosionLaplaceWeight (((n : ℝ) + 1)⁻¹)
        (nonExplosionTotalTime holding ω) ∂μ =
      ∫⁻ ω, nonExplosionRateLaplaceProduct (((n : ℝ) + 1)⁻¹)
        (fun k => rate (Z k ω)) ∂μ :=
    hTransform (((n : ℝ) + 1)⁻¹) (by positivity)
  exact nonExplosion_probability_eq_summableReciprocal_rates
    μ (nonExplosionTotalTime holding) hTotalMeas
    (fun k ω => rate (Z k ω))
    (fun k => (hRateMeas.comp (hZMeas k)))
    (fun k ω => hRate (Z k ω)) hLaplaceIdentity

/-- The final criterion on the source infinite path × clock product model.

`hFinitePrefix` is the explicit bridge that the preceding finite-history
calculation must supply after transporting each finite prefix to this infinite
product space. `hHoldingMeas` is the corresponding path/clock evaluation
measurability contract. The path law itself is arbitrary; no Markov property
or recurrence property is assumed here. -/
theorem nonExplosion_infiniteClockModel_criterion
    {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    (pathLaw : Measure (ℕ → S)) [IsProbabilityMeasure pathLaw]
    (rate : S → ℝ) (hRate : ∀ z, 0 < rate z)
    (hRateMeas : Measurable rate)
    (hHoldingMeas : ∀ k, Measurable
      (fun ω : nonExplosionInfiniteClockSpace S =>
        nonExplosionInfiniteClockHolding ω k))
    (hFinitePrefix : ∀ θ, 0 < θ → ∀ n,
      ∫⁻ ω, nonExplosionLaplaceWeight θ
        (nonExplosionPartialTime
          (fun k ω => nonExplosionInfiniteClockHolding ω k) n ω)
        ∂(nonExplosionInfiniteClockMeasure pathLaw rate) =
      ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate
        (fun k ω => ω.1 k) n ω ∂(nonExplosionInfiniteClockMeasure pathLaw rate)) :
    (nonExplosionInfiniteClockMeasure pathLaw rate)
      {ω | nonExplosionTotalTime
        (fun k ω => nonExplosionInfiniteClockHolding ω k) ω ≠ ∞} =
    (nonExplosionInfiniteClockMeasure pathLaw rate)
      {ω | Summable (fun k => 1 / rate (ω.1 k))} := by
  classical
  letI : ∀ q : S × ℕ, IsProbabilityMeasure (expMeasure (rate q.1)) :=
    fun q => isProbabilityMeasure_expMeasure (hRate q.1)
  let clockLaw := nonExplosionClockProductMeasure rate
  haveI : IsProbabilityMeasure clockLaw := by
    refine ⟨?_⟩
    simp [clockLaw, nonExplosionClockProductMeasure, Measure.infinitePi_eq_pi]
  let μ := nonExplosionInfiniteClockMeasure pathLaw rate
  have hμprob : μ Set.univ = 1 := by
    rw [show μ = pathLaw.prod clockLaw by rfl,
      ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  haveI : IsProbabilityMeasure μ := ⟨hμprob⟩
  have hZMeas (k : ℕ) :
      Measurable (fun ω : nonExplosionInfiniteClockSpace S => ω.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hRates : ∀ z, 0 < rate z := hRate
  exact nonExplosion_probability_eq_summableReciprocalRates_of_finitePrefix
    μ (fun k ω => nonExplosionInfiniteClockHolding ω k)
    (fun k ω => ω.1 k) rate hRates
    hHoldingMeas hZMeas hRateMeas hFinitePrefix

end ProSto.Poisson
