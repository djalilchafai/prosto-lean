import ProSto.Martingales.DoobStoppingConditionalIncrementBound
import ProSto.Martingales.DoobStoppingTailSum
import ProSto.Martingales.DoobStoppingPathwiseDomination

/-!
# Expected variation bound in Doob's stopping theorem

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (ii)(c),
lines 671–680. The source defines
`D = |M₀| + Σ_{k≥1} |M_k-M_{k-1}| 1_{T≥k}`. Here `D` is represented as an
ENNReal-valued nonnegative series, so Tonelli applies directly. Each term is
bounded using `stopping_increment_integral_le_conditional_bound`; the sum of
the tail probabilities is converted to `E(T)` by
`stoppingTime_lintegral_eq_tsum_tail`. The conclusion is an ENNReal integral
bound, so no real/ENNReal identification is left implicit. Under the source
hypothesis `E(T)<∞`, the right side is finite because `M₀` is integrable by
the martingale assumption. The stopping time is finite-valued, as in
`DoobStoppedProcess.lean`.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

/-- ENNReal version of the dominating variable `D` in the course. The
increment series has finite support on each trajectory because `T` is
finite-valued. -/
noncomputable def doobVariationLintegrand {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |M 0 ω| + ∑' n : ℕ,
    ENNReal.ofReal ((Set.indicator {ω | n + 1 ≤ T ω} (fun _ => (1 : ℝ)) ω) *
      |M (n + 1) ω - M n ω|)

private theorem sum_successor_increments_eq_Icc
    {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) :
    ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |M (n + 1) ω - M n ω|) =
        ∑ k ∈ Finset.Icc 1 N, |M k ω - M (k - 1) ω| := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      rw [Finset.sum_Icc_succ_top (a := 1) (b := N)
        (f := fun k => |M k ω - M (k - 1) ω|) (by omega)]
      rw [ih]
      congr 1

/-- The course's finite expression for `D` equals its ENNReal series
representation, since every increment term vanishes after the finite value of
`T`. -/
theorem doobVariationLintegrand_eq_finite_bound
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (ω : Ω) :
    doobVariationLintegrand M T ω =
      ENNReal.ofReal (doobVariationBound M T ω) := by
  let f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal
    ((Set.indicator {ω | n + 1 ≤ T ω} (fun _ => (1 : ℝ)) ω) *
      |M (n + 1) ω - M n ω|)
  have htsum : ∑' n : ℕ, f n =
      ∑ n ∈ Finset.range (T ω), ENNReal.ofReal |M (n + 1) ω - M n ω| := by
    rw [tsum_eq_sum (f := f) (s := Finset.range (T ω))]
    · apply Finset.sum_congr rfl
      intro n hn
      have hn' : n < T ω := Finset.mem_range.mp hn
      have hactive : n + 1 ≤ T ω := by omega
      simp [f, hn']
    · intro n hn
      have hlarge : T ω ≤ n := Nat.le_of_not_gt (by
        simpa only [Finset.mem_range] using hn)
      have hnot : ¬ n < T ω := not_lt.mpr hlarge
      simp [f, hnot]
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.Icc 1 (T ω), |M k ω - M (k - 1) ω| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  change ENNReal.ofReal |M 0 ω| + ∑' n, f n = _
  rw [htsum]
  have hrange_nonneg :
      0 ≤ ∑ n ∈ Finset.range (T ω), |M (n + 1) ω - M n ω| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n hn => abs_nonneg _)]
  rw [← ENNReal.ofReal_add (abs_nonneg _ ) hrange_nonneg]
  rw [sum_successor_increments_eq_Icc M ω]
  simp [doobVariationBound]

/-- The pathwise domination from the preceding formalization applies directly
to this ENNReal series representation of `D`. -/
theorem stoppedAt_abs_le_doobVariationLintegrand
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal |stoppedAt M T n ω| ≤ doobVariationLintegrand M T ω := by
  rw [doobVariationLintegrand_eq_finite_bound]
  exact ENNReal.ofReal_le_ofReal
    (stoppedAt_abs_le_doobVariationBound M T n ω)

/-- The source's expectation estimate `E(D) ≤ E|M₀| + C E(T)`, using the
conditional oscillation bound at each time. -/
theorem doobVariation_lintegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (C : ℝ) (hC : 0 ≤ C)
    (hOsc : ∀ n, ∀ᵐ ω ∂μ,
      μ[(fun ω => |M (n + 1) ω - M n ω|) | ℱ n] ω ≤ C) :
    (∫⁻ ω, doobVariationLintegrand M T ω ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal |M 0 ω| ∂μ) +
        ENNReal.ofReal C * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ) := by
  let base : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal |M 0 ω|
  let term : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal ((Set.indicator {ω | n + 1 ≤ T ω} (fun _ => (1 : ℝ)) ω) *
      |M (n + 1) ω - M n ω|)
  have hbase_meas : Measurable base := by
    have hM0 : Measurable (M 0) :=
      ((hM.stronglyAdapted 0).mono (ℱ.le 0)).measurable
    exact ENNReal.measurable_ofReal.comp (measurable_abs.comp hM0)
  have hterm_meas (n : ℕ) : Measurable (term n) := by
    have hMn : Measurable (M n) :=
      ((hM.stronglyAdapted n).mono (ℱ.le n)).measurable
    have hMnext : Measurable (M (n + 1)) :=
      ((hM.stronglyAdapted (n + 1)).mono (ℱ.le (n + 1))).measurable
    have hA : MeasurableSet {ω | n + 1 ≤ T ω} := by
      have hcompl : {ω | n + 1 ≤ T ω} = {ω | T ω ≤ n}ᶜ := by
        ext ω
        simp
      rw [hcompl]
      exact ((ℱ.le n) _ (hT n)).compl
    have hdelta : Measurable (fun ω => |M (n + 1) ω - M n ω|) :=
      measurable_abs.comp (hMnext.sub hMn)
    have hindicator : Measurable (Set.indicator {ω | n + 1 ≤ T ω}
        (fun _ : Ω => (1 : ℝ))) := measurable_const.indicator hA
    exact ENNReal.measurable_ofReal.comp (hindicator.mul hdelta)
  have hterm_bound (n : ℕ) :
      ∫⁻ ω, term n ω ∂μ ≤ ENNReal.ofReal C * μ {ω | n + 1 ≤ T ω} := by
    let A : Set Ω := {ω | n + 1 ≤ T ω}
    let f : Ω → ℝ := fun ω =>
      (Set.indicator A (fun _ => (1 : ℝ)) ω) * |M (n + 1) ω - M n ω|
    have hA : MeasurableSet[ℱ n] A := by
      have hcompl : A = {ω | T ω ≤ n}ᶜ := by
        ext ω
        simp [A]
      rw [hcompl]
      exact (hT n).compl
    have hAmeas : MeasurableSet A := (ℱ.le n) A hA
    have hd_int : Integrable (fun ω => |M (n + 1) ω - M n ω|) μ := by
      exact ((hM.integrable (n + 1)).sub (hM.integrable n)).abs
    have hf_int : Integrable f μ := by
      have h := hd_int.indicator hAmeas
      apply h.congr
      filter_upwards with ω
      simp [f, Set.indicator_apply]
    have hf_nonneg : 0 ≤ᵐ[μ] f := by
      filter_upwards with ω
      by_cases hω : ω ∈ A <;> simp [f, hω]
    have hcost := stopping_increment_integral_le_conditional_bound
      μ ℱ M hM T hT C hOsc n
    have hLintegralEq :
        ENNReal.ofReal (∫ ω, f ω ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg
    have hterm_eq : (fun ω => term n ω) = fun ω => ENNReal.ofReal (f ω) := by
      funext ω
      rfl
    calc
      (∫⁻ ω, term n ω ∂μ) = ENNReal.ofReal (∫ ω, f ω ∂μ) := by
        rw [hterm_eq, ← hLintegralEq]
      _ ≤ ENNReal.ofReal (C * μ.real A) := ENNReal.ofReal_le_ofReal hcost
      _ = ENNReal.ofReal C * μ A := by
        rw [ENNReal.ofReal_mul hC]
        simp [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ A)]
  have hseries_meas : ∀ n, AEMeasurable (term n) μ :=
    fun n => (hterm_meas n).aemeasurable
  have hbase_ae : AEMeasurable base μ := hbase_meas.aemeasurable
  have hseries_integral :
      (∫⁻ ω, ∑' n : ℕ, term n ω ∂μ) = ∑' n : ℕ, ∫⁻ ω, term n ω ∂μ :=
    lintegral_tsum hseries_meas
  have hsum_bound :
      (∑' n : ℕ, ∫⁻ ω, term n ω ∂μ) ≤
        ENNReal.ofReal C * (∑' n : ℕ, μ {ω | n + 1 ≤ T ω}) :=
    calc
      (∑' n : ℕ, ∫⁻ ω, term n ω ∂μ) ≤
          ∑' n : ℕ, ENNReal.ofReal C * μ {ω | n + 1 ≤ T ω} :=
        ENNReal.tsum_le_tsum hterm_bound
      _ = ENNReal.ofReal C * (∑' n : ℕ, μ {ω | n + 1 ≤ T ω}) :=
        ENNReal.tsum_mul_left
  have htail := stoppingTime_lintegral_eq_tsum_tail μ ℱ T hT
  change (∫⁻ ω, base ω + ∑' n : ℕ, term n ω ∂μ) ≤ _
  rw [lintegral_add_left' hbase_ae, hseries_integral]
  calc
    (∫⁻ ω, base ω ∂μ) + ∑' n : ℕ, ∫⁻ ω, term n ω ∂μ
        ≤ (∫⁻ ω, base ω ∂μ) +
          ENNReal.ofReal C * (∑' n : ℕ, μ {ω | n + 1 ≤ T ω}) :=
            add_le_add_right hsum_bound _
    _ = (∫⁻ ω, base ω ∂μ) +
        ENNReal.ofReal C * (∫⁻ ω, (T ω : ℝ≥0∞) ∂μ) := by
          rw [← htail]

end ProSto.Martingales
