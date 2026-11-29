import ProSto.Poisson.ExponentialClockSourceCumulative
import ProSto.Poisson.NonExplosionLaplaceMonotoneLimit

/-! The infinite-product calculation for cumulative exponential clocks in lines 300–319.
Successive finite products of the Laplace factors decrease, whereas products of
the reciprocal factors increase and may have infinite limit. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

set_option maxHeartbeats 650000 in
theorem source_clock_infinite_laplace_product {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hLaw : ∀ i, HasLaw (E i) (expMeasure (r i)) μ)
    (hi : iIndepFun E μ) :
    let L := ∫⁻ ω, nonExplosionLaplaceWeight 1 (exponentialClockTotal E ω) ∂μ
    let A := ⨅ n : ℕ, ENNReal.ofReal (∏ i ∈ Finset.range (n+1), ∫ ω, Real.exp (-E i ω) ∂μ)
    let B := ⨅ n : ℕ, ENNReal.ofReal (∏ i ∈ Finset.range (n+1), r i / (1+r i))
    let C := ⨆ n : ℕ, ENNReal.ofReal (∏ i ∈ Finset.range (n+1), (1+1/r i))
    L = A ∧ A = B ∧ B = C⁻¹ ∧ (¬ Summable (fun i => 1/r i) → L=0 ∧
      μ {ω | exponentialClockTotal E ω=∞}=1) := by
  intro L A B C
  let holding := fun i ω => ENNReal.ofReal (E i ω)
  let partialProduct := fun n ω => ∏ i ∈ Finset.range (n+1), Real.exp (-E i ω)
  let q := fun n ω => ENNReal.ofReal (partialProduct n ω)
  have mae (n) : AEMeasurable (partialProduct n) μ :=
    (Finset.range (n+1)).aemeasurable_fun_prod fun i _ => Real.measurable_exp.comp_aemeasurable
      (measurable_neg.comp_aemeasurable (hLaw i).aemeasurable)
  have bound (n) : ∀ᵐ ω ∂μ, 0 ≤ partialProduct n ω ∧ partialProduct n ω ≤ 1 := by
    filter_upwards [exponential_clocks_nonnegative_ae μ E r hLaw] with ω hω
    exact ⟨Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le), Finset.prod_le_one₀
      (fun i _ => (Real.exp_pos _).le) fun i _ => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hω i))⟩
  have qint (n) : ∫⁻ ω, q n ω ∂μ = ENNReal.ofReal (∫ ω, partialProduct n ω ∂μ) := by
    apply Eq.symm
    apply ofReal_integral_eq_lintegral_ofReal _ ((bound n).mono fun _ h => h.1)
    apply Integrable.mono' (integrable_const (1:ℝ)) (mae n).aestronglyMeasurable
    filter_upwards [bound n] with ω hω
    simpa [Real.norm_eq_abs,abs_of_nonneg hω.1] using hω.2
  have point : ∀ᵐ ω ∂μ, ∀ n, q n ω =
      nonExplosionLaplaceWeight 1 (nonExplosionPartialTime holding n ω) := by
    filter_upwards [exponential_clocks_nonnegative_ae μ E r hLaw] with ω hω n
    have he := ENNReal.ofReal_sum_of_nonneg (s:=Finset.range (n+1)) (fun i _ => hω i)
    simp only [nonExplosionPartialTime,holding,← he,nonExplosionLaplaceWeight,
      ENNReal.ofReal_ne_top,ite_false,ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => hω i),
      neg_one_mul,q,partialProduct,← Real.exp_sum,Finset.sum_neg_distrib]
  have htotal (ω) : exponentialClockTotal E ω=nonExplosionTotalTime holding ω :=
    ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)
  have eqLA : L=A := by
    calc
      L = ∫⁻ ω, ⨅ n, q n ω ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [point] with ω hω
        rw [htotal,← nonExplosionLaplaceWeight_iInf_partialTime 1 zero_lt_one holding ω]
        exact iInf_congr fun n => (hω n).symm
      _ = ⨅ n, ∫⁻ ω, q n ω ∂μ := by
        apply lintegral_iInf' (f:=q) (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (mae n))
        · filter_upwards [point] with ω hω i j hij
          change q j ω ≤ q i ω
          rw [hω,hω]
          exact nonExplosionLaplaceWeight_antitone 1 zero_le_one (nonExplosionPartialTime_monotone holding ω hij)
        · rw [qint]
          exact ENNReal.ofReal_ne_top
      _ = A := by
        apply iInf_congr
        intro n
        rw [qint]
        exact congrArg ENNReal.ofReal (independent_exp_transform_partial_product μ E
          (fun i => (hLaw i).aemeasurable) hi (n+1))
  have eqAB : A=B := by
    apply iInf_congr
    intro n
    exact congrArg ENNReal.ofReal (Finset.prod_congr rfl fun i _ => hasLaw_exp_laplace_at_one (E i) (r i) (hLaw i) (hr i))
  have eqBC : B=C⁻¹ := by
    dsimp [C,B]
    rw [ENNReal.inv_iSup]
    apply iInf_congr
    intro n
    have pos : 0 < ∏ i ∈ Finset.range (n+1), (1+1/r i) :=
      Finset.prod_pos fun i _ => add_pos zero_lt_one (one_div_pos.mpr (hr i))
    rw [← ENNReal.ofReal_inv_of_pos pos,← Finset.prod_inv_distrib]
    apply congrArg ENNReal.ofReal
    apply Finset.prod_congr rfl
    intro i _
    field_simp [(hr i).ne',show 1+r i ≠ 0 by linarith [hr i]]
    rw [add_comm 1,div_self (by linarith [hr i])]
  refine ⟨eqLA,eqAB,eqBC,?_⟩
  intro h
  have ht := (reciprocal_laplace_partial_product_tendsto_zero r hr h).comp
    (tendsto_add_atTop_nat 1)
  have hB : B=0 := by
    apply le_antisymm _ zero_le
    have limit := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=B))
      (by simpa only [ENNReal.ofReal_zero] using limit)
    intro n
    exact iInf_le _ n
  have hL := eqLA.trans (eqAB.trans hB)
  refine ⟨hL,?_⟩
  have mTotal : AEMeasurable (exponentialClockTotal E) μ := AEMeasurable.tsum fun i =>
    ENNReal.measurable_ofReal.comp_aemeasurable (hLaw i).aemeasurable
  have mWeight : Measurable (nonExplosionLaplaceWeight 1) := by
    unfold nonExplosionLaplaceWeight
    exact Measurable.ite (measurableSet_singleton ∞) measurable_const (by fun_prop)
  have weightZero := (lintegral_eq_zero_iff' (mWeight.comp_aemeasurable mTotal)).mp hL
  have full : {ω | exponentialClockTotal E ω=∞} =ᵐ[μ] Set.univ := by
    filter_upwards [weightZero] with ω hω
    apply propext
    change (exponentialClockTotal E ω=∞) ↔ True
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    by_contra hfinite
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' (by
      simpa [Function.comp_def,nonExplosionLaplaceWeight,hfinite] using hω)
  rw [measure_congr full,measure_univ]

end ProSto.Poisson
