import ProSto.Martingales.DoobStoppingSourceLimits
import ProSto.Martingales.DoobStoppingExpectedVariation
import Mathlib.Basic.Real.ENatENNReal

/-!
# Conditional variation bound at an original possibly infinite stopping time

Source: `ch-martingales.tex:doobstopping`, proof of (ii)(c). The extended
stopping-time expectation is used literally, with infinite values retained.
The source Tonelli/tail calculation is valid for every adapted integrable
real process, so it also supplies the submartingale and supermartingale cases.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Martingales

def sourceStoppingTimeValue {Ω : Type*} (T : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENat.toENNReal (T ω)

theorem sourceStoppingTimeValue_eq_survival_sum
    {Ω : Type*} (T : Ω → WithTop ℕ) (ω : Ω) :
    sourceStoppingTimeValue T ω = ∑' k : ℕ, if (k : WithTop ℕ) < T ω then 1 else 0 := by
  classical
  change ENat.toENNReal (T ω) = _
  cases ht : T ω with
  | top =>
    change (⊤ : ℝ≥0∞) = _
    simp
  | coe t =>
    change (t : ℝ≥0∞) = ∑' k : ℕ, if (k : WithTop ℕ) < (t : WithTop ℕ) then 1 else 0
    simp only [Nat.cast_withTop, WithTop.coe_lt_coe]
    calc
      (t : ℝ≥0∞) = ∑ k ∈ Finset.range t, (1 : ℝ≥0∞) := by simp
      _ = ∑ k ∈ Finset.range t, if k < t then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [Finset.mem_range.mp hk]
      _ = _ := by
        symm
        apply tsum_eq_sum
        intro k hk
        simp only [Finset.mem_range] at hk
        simp [hk]

/-- Source E(T)=sum P(T>k), including genuine infinite values. -/
theorem source_stoppingTime_lintegral_survival
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    Measurable (sourceStoppingTimeValue T) ∧
      (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) = ∑' k : ℕ, μ {ω | (k : WithTop ℕ) < T ω} := by
  let g : ℕ → Ω → ℝ≥0∞ := fun k ω => if (k : WithTop ℕ) < T ω then 1 else 0
  have hm (k : ℕ) : Measurable (g k) :=
    Measurable.ite ((ℱ.le k) _ (hT.measurableSet_gt k)) measurable_const measurable_const
  have he : sourceStoppingTimeValue T = fun ω => ∑' k, g k ω := by
    funext ω
    exact sourceStoppingTimeValue_eq_survival_sum T ω
  constructor
  · rw [he]
    exact Measurable.tsum hm
  · rw [he, lintegral_tsum (fun k => (hm k).aemeasurable)]
    apply tsum_congr
    intro k
    have heq : g k = Set.indicator {ω | (k : WithTop ℕ) < T ω} (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp [g, Set.indicator_apply]
    rw [heq]
    have hh := lintegral_indicator (μ := μ) ((ℱ.le k) _ (hT.measurableSet_gt k)) (fun _ => (1 : ℝ≥0∞))
    simpa only [Nat.cast_withTop, lintegral_const, one_mul, Measure.restrict_apply_univ] using hh

/-- Finite expected time forces the original stopping time finite almost surely. -/
theorem source_stoppingTime_ae_finite_of_finite_mean
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hmean : (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) < ⊤) :
    ∀ᵐ ω ∂μ, T ω ≠ ⊤ := by
  have hf := ae_lt_top (source_stoppingTime_lintegral_survival μ ℱ T hT).1 hmean.ne
  filter_upwards [hf] with ω hω
  intro he
  change ENat.toENNReal (T ω) < ⊤ at hω
  rw [he] at hω
  exact (lt_irrefl (⊤ : ℝ≥0∞)) hω

/-- The local conditional oscillation estimate on a source survival event. -/
theorem source_survival_increment_lintegral_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ] fun _ => C)
    (n : ℕ) :
    (∫⁻ ω, Set.indicator {ω | (n : WithTop ℕ) < T ω}
      (fun ω => ENNReal.ofReal |X (n + 1) ω - X n ω|) ω ∂μ) ≤
      ENNReal.ofReal C * μ {ω | (n : WithTop ℕ) < T ω} := by
  let A := {ω | (n : WithTop ℕ) < T ω}
  let d : Ω → ℝ := fun ω => |X (n + 1) ω - X n ω|
  have hA : MeasurableSet[ℱ n] A := hT.measurableSet_gt n
  have hAm : MeasurableSet A := (ℱ.le n) _ hA
  have hd : Integrable d μ := ((hi (n + 1)).sub (hi n)).abs
  have hdn : 0 ≤ᵐ[μ] d := Eventually.of_forall (fun ω => abs_nonneg _)
  have hb : (∫ ω in A, d ω ∂μ) ≤ C * μ.real A := by
    rw [← setIntegral_condExp (ℱ.le n) hd hA]
    calc
      (∫ ω in A, μ[d | ℱ n] ω ∂μ) ≤ ∫ _ in A, C ∂μ :=
        setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const C).integrableOn
          (hosc n)
      _ = C * μ.real A := by simp [mul_comm]
  change (∫⁻ ω, Set.indicator A (fun ω => ENNReal.ofReal (d ω)) ω ∂μ) ≤
    ENNReal.ofReal C * μ A
  rw [lintegral_indicator hAm, ← ofReal_integral_eq_lintegral_ofReal hd.integrableOn
    (hdn.filter_mono ae_restrict_le)]
  calc
    ENNReal.ofReal (∫ ω in A, d ω ∂μ) ≤ ENNReal.ofReal (C * μ.real A) :=
      ENNReal.ofReal_le_ofReal hb
    _ = _ := by rw [ENNReal.ofReal_mul hC]; simp [Measure.real_def]

/-- The literal extended nonnegative variation series in the source proof. -/
def sourceStoppingVariation {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal |X 0 ω| + ∑' k : ℕ,
    Set.indicator {ω | (k : WithTop ℕ) < T ω}
      (fun ω => ENNReal.ofReal |X (k + 1) ω - X k ω|) ω

theorem sourceStoppingVariation_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T) :
    Measurable (sourceStoppingVariation X T) := by
  have hbase : Measurable (fun ω => ENNReal.ofReal |X 0 ω|) := (hm 0).abs.ennreal_ofReal
  have hs : Measurable (fun ω => ∑' k : ℕ,
      Set.indicator {ω | (k : WithTop ℕ) < T ω}
        (fun ω => ENNReal.ofReal |X (k + 1) ω - X k ω|) ω) := by
    apply Measurable.tsum
    intro k
    exact (((hm (k + 1)).sub (hm k)).abs.ennreal_ofReal).indicator
      ((ℱ.le k) _ (hT.measurableSet_gt k))
  exact hbase.add hs

/-- Tonelli and the conditional oscillation bound give exactly E|X0|+C E(T). -/
theorem sourceStoppingVariation_lintegral_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ] fun _ => C) :
    (∫⁻ ω, sourceStoppingVariation X T ω ∂μ) ≤
      (∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂μ) +
        ENNReal.ofReal C * (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) := by
  have hterm (k : ℕ) : Measurable
      (Set.indicator {ω | (k : WithTop ℕ) < T ω}
        (fun ω => ENNReal.ofReal |X (k + 1) ω - X k ω|)) :=
    (((hm (k + 1)).sub (hm k)).abs.ennreal_ofReal).indicator
      ((ℱ.le k) _ (hT.measurableSet_gt k))
  change (∫⁻ ω, ENNReal.ofReal |X 0 ω| + ∑' k : ℕ,
    Set.indicator {ω | (k : WithTop ℕ) < T ω}
      (fun ω => ENNReal.ofReal |X (k + 1) ω - X k ω|) ω ∂μ) ≤ _
  rw [lintegral_add_left' (hm 0).abs.ennreal_ofReal.aemeasurable,
    lintegral_tsum (fun k => (hterm k).aemeasurable),
    (source_stoppingTime_lintegral_survival μ ℱ T hT).2, ← ENNReal.tsum_mul_left]
  exact add_le_add_right (ENNReal.tsum_le_tsum
    (fun k => source_survival_increment_lintegral_bound μ ℱ X hi T hT C hC hosc k)) _

/-- Pointwise finite-time identification; no finite-time map is asserted stopping. -/
theorem sourceStoppedProcess_of_finite_value
    {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (n : ℕ) (ω : Ω) (t : ℕ) (ht : T ω = (t : WithTop ℕ)) :
    stoppedProcess X T n ω = stoppedAt X (fun _ => t) n ω := by
  simp only [stoppedProcess, stoppedAt, ht, Nat.cast_withTop]
  have hc : min (n : WithTop ℕ) (t : WithTop ℕ) = ((min n t : ℕ) : WithTop ℕ) := by
    norm_cast
  simp only [Nat.cast_withTop] at hc
  rw [hc]
  exact congrArg (fun k : ℕ => X k ω)
    (WithTop.untopD_coe (Classical.arbitrary ℕ) (min n t))

/-- On a finite-time path the new series is precisely the source finite majorant. -/
theorem sourceStoppingVariation_eq_finite_path
    {Ω : Type*} (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (ω : Ω) (t : ℕ)
    (ht : T ω = (t : WithTop ℕ)) :
    sourceStoppingVariation X T ω = doobVariationLintegrand X (fun _ => t) ω := by
  classical
  unfold sourceStoppingVariation doobVariationLintegrand
  congr 1
  apply tsum_congr
  intro k
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ht, Nat.cast_withTop, WithTop.coe_lt_coe]
  by_cases hk : k < t
  · have hkt : k + 1 ≤ t := hk
    simp only [hk, hkt, ite_true, one_mul]
  · have hkt : ¬ k + 1 ≤ t := by omega
    simp only [hk, hkt, ite_false, zero_mul, ENNReal.ofReal_zero]

/-- The exact source variation series supplies a real integrable dominator
from finite E(T), including times infinite on null sets. -/
theorem sourceStoppingVariation_integrable_dominator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hi : ∀ n, Integrable (X n) μ) (hm : ∀ n, Measurable (X n))
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (C : ℝ) (hC : 0 ≤ C)
    (hosc : ∀ n, μ[(fun ω => |X (n + 1) ω - X n ω|) | ℱ n] ≤ᵐ[μ] fun _ => C)
    (hmean : (∫⁻ ω, sourceStoppingTimeValue T ω ∂μ) < ⊤) :
    Integrable (fun ω => (sourceStoppingVariation X T ω).toReal) μ ∧
      ∀ n, ∀ᵐ ω ∂μ, ‖stoppedProcess X T n ω‖ ≤ (sourceStoppingVariation X T ω).toReal := by
  have hbase : (∫⁻ ω, ENNReal.ofReal |X 0 ω| ∂μ) < ⊤ := by
    exact ((lintegral_ofReal_ne_top_iff_integrable (hm 0).abs.aestronglyMeasurable
      (Eventually.of_forall (fun ω => abs_nonneg (X 0 ω)))).mpr (hi 0).abs).lt_top
  have hfin : (∫⁻ ω, sourceStoppingVariation X T ω ∂μ) < ⊤ :=
    lt_of_le_of_lt (sourceStoppingVariation_lintegral_bound μ ℱ X hi hm T hT C hC hosc)
      (ENNReal.add_lt_top.mpr ⟨hbase, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmean⟩)
  have hvm := sourceStoppingVariation_measurable ℱ X hm T hT
  have hvf := ae_lt_top hvm hfin.ne
  have htf := source_stoppingTime_ae_finite_of_finite_mean μ ℱ T hT hmean
  refine ⟨integrable_toReal_of_lintegral_ne_top hvm.aemeasurable hfin.ne, ?_⟩
  intro n
  filter_upwards [hvf, htf] with ω hv htfinite
  cases ht : T ω with
  | top => exact (htfinite ht).elim
  | coe t =>
    have hvs := sourceStoppingVariation_eq_finite_path X T ω t (by simpa only [Nat.cast_withTop] using ht)
    have hsp := sourceStoppedProcess_of_finite_value X T n ω t
      (by simpa only [Nat.cast_withTop] using ht)
    have hb : ENNReal.ofReal ‖stoppedProcess X T n ω‖ ≤ sourceStoppingVariation X T ω := by
      rw [hvs, hsp, Real.norm_eq_abs]
      exact stoppedAt_abs_le_doobVariationLintegrand X (fun _ => t) n ω
    have hr := ENNReal.toReal_mono hv.ne hb
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hr

end ProSto.Martingales
