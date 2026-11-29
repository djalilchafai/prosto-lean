import ProSto.Basics.SourceCantelliIndicatorArgument
import ProSto.Basics.SourceSetDualityAndImageTests
import ProSto.Basics.ArchivedL4CenteredStrongLaw
import ProSto.Basics.ArchivedL4AveragesCounterexample
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Borel–Cantelli section of ch-rappels.tex, lines 464–518. -/
open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

/-- Lines 466–473: the two displayed descriptions of the lower and upper limits
of an arbitrary sequence of subsets (measurability is not needed). -/
theorem source_event_liminf_limsup_descriptions {Ω : Type*} (A : ℕ → Set Ω) :
    liminf A atTop = ⋃ n, ⋂ m ≥ n, A m ∧
    liminf A atTop = {ω | ∃ N, ∀ n ≥ N, ω ∈ A n} ∧
    limsup A atTop = ⋂ n, ⋃ m ≥ n, A m ∧
    limsup A atTop = {ω | {n | ω ∈ A n}.Infinite} := by
  refine ⟨liminf_eq_iSup_iInf_of_nat,?_,limsup_eq_iInf_iSup_of_nat,?_⟩
  · ext ω
    simp only [mem_liminf_iff_eventually_mem, eventually_atTop, mem_ofPred_eq]
  · ext ω
    rw [mem_limsup_iff_frequently_mem, ← Nat.cofinite_eq_atTop,
      frequently_cofinite_iff_infinite]
    rfl

/-- Line 474: complement duality (reusing the accepted endpoint). -/
theorem source_event_liminf_complement_duality {Ω : Type*} (A : ℕ → Set Ω) :
    (liminf (fun n => (A n)ᶜ) atTop)ᶜ = limsup A atTop :=
  source_complement_liminf_complements A

/-- Lines 474–476: pointwise identities for the real indicators,
`limsup 1_{A_n} = 1_{limsup A_n}` and `liminf 1_{A_n} = 1_{liminf A_n}`. -/
theorem source_indicator_limsup_liminf {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    limsup (fun n => (A n).indicator (fun _ => (1:ℝ)) ω) atTop
      = (limsup A atTop).indicator (fun _ => (1:ℝ)) ω ∧
    liminf (fun n => (A n).indicator (fun _ => (1:ℝ)) ω) atTop
      = (liminf A atTop).indicator (fun _ => (1:ℝ)) ω := by
  classical
  set u : ℕ → ℝ := fun n => (A n).indicator (fun _ => (1:ℝ)) ω with hu
  have h01 (n : ℕ) : 0 ≤ u n ∧ u n ≤ 1 := by
    simp only [hu, Set.indicator]; split_ifs <;> norm_num
  have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, fun n => (h01 n).2⟩
  have hbdd' : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨0, fun n => (h01 n).1⟩
  constructor
  · by_cases hω : ω ∈ limsup A atTop
    · rw [Set.indicator_of_mem hω]
      have hf : ∃ᶠ n in atTop, ω ∈ A n := mem_limsup_iff_frequently_mem.mp hω
      apply le_antisymm
      · exact limsup_le_of_le hbdd'.isCoboundedUnder_le (Eventually.of_forall fun n => (h01 n).2)
      · apply le_limsup_of_frequently_le _ hbdd
        exact hf.mono fun n hn => by simp [hu, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hω]
      have he : ∀ᶠ n in atTop, ω ∉ A n := by
        rw [mem_limsup_iff_frequently_mem, not_frequently] at hω; exact hω
      have : u =ᶠ[atTop] fun _ => (0:ℝ) := he.mono fun n hn => by simp [hu, Set.indicator_of_notMem hn]
      rw [limsup_congr this, limsup_const]
  · by_cases hω : ω ∈ liminf A atTop
    · rw [Set.indicator_of_mem hω]
      have he : ∀ᶠ n in atTop, ω ∈ A n := mem_liminf_iff_eventually_mem.mp hω
      have : u =ᶠ[atTop] fun _ => (1:ℝ) := he.mono fun n hn => by simp [hu, Set.indicator_of_mem hn]
      rw [liminf_congr this, liminf_const]
    · rw [Set.indicator_of_notMem hω]
      have hf : ∃ᶠ n in atTop, ω ∉ A n := by
        rw [mem_liminf_iff_eventually_mem, not_eventually] at hω; exact hω
      apply le_antisymm
      · apply liminf_le_of_frequently_le _ hbdd'
        exact hf.mono fun n hn => by simp [hu, Set.indicator_of_notMem hn]
      · exact le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall fun n => (h01 n).1)

/-- Line 478–479 (Cantelli): summable probabilities give a null upper limit.
Neither measurability nor independence is needed. -/
theorem source_borel_cantelli_first {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (h : (∑' n, P (A n)) < ∞) :
    P (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero h.ne

/-- Lines 480–482 (Borel zero–one law): independent events with divergent
probability series have an upper limit of probability one. -/
theorem source_borel_cantelli_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hm : ∀ n, MeasurableSet (A n)) (hi : iIndepSet A P) (h : (∑' n, P (A n)) = ∞) :
    P (limsup A atTop) = 1 :=
  measure_limsup_eq_one hm hi h

/-- Lines 495–501 (commented archive), literal reading is FALSE: independent
variables bounded in `L⁴` but not centred (here `X_n = 1`) have averages that
neither are `O(n⁻²)` in fourth moment nor tend to `0` almost surely. -/
theorem source_archived_uncentered_L4_counterexample :
    iIndepFun archivedL4ConstantSequence archivedL4Measure ∧
    (∀ n, MemLp (archivedL4ConstantSequence n) 4 archivedL4Measure) ∧
    (∀ n, (∫ ω, (archivedL4ConstantSequence n ω)^4 ∂archivedL4Measure) ≤ 1) ∧
    ¬ (∀ᵐ ω ∂archivedL4Measure, Tendsto (fun n => archivedL4ConstantAverage n ω) atTop (𝓝 0)) ∧
    ¬ IsBigO atTop (fun n => ∫ ω, (archivedL4ConstantAverage n ω)^4 ∂archivedL4Measure)
      (fun n : ℕ => 1/(n:ℝ)^2) :=
  archived_uncentered_L4_source_counterexample

/-- Corrected companion (labelled correction: the zero-mean hypothesis is
ADDED to ch-rappels.tex lines 495–501). -/
theorem source_archived_centered_L4_corrected {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hX : ∀ k, MemLp (X k) 4 P) (h0 : ∀ k, (∫ ω, X k ω ∂P) = 0)
    (hBound : ∃ C : ℝ, ∀ k, (∫ ω, X k ω^4 ∂P) ≤ C) :
    IsBigO atTop (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P)
      (fun n : ℕ => 1/(n:ℝ)^2) ∧
    Summable (fun n => ∫ ω, archivedL4CenteredAverage X n ω^4 ∂P) ∧
    (∀ᵐ ω ∂P, Summable (fun n => archivedL4CenteredAverage X n ω^4) ∧
      Tendsto (fun n => archivedL4CenteredAverage X n ω) atTop (𝓝 0)) :=
  archivedL4Centered_corrected_source_theorem X hm hi hX h0 hBound

/-- Lines 504–508: if `∑ P(|Xₙ - X| ≥ ε) < ∞` for every `ε > 0`, then for each
`ε > 0` almost surely `|Xₙ - X| < ε` eventually, and almost surely `Xₙ → X`.
No measurability is required (outer-measure Borel–Cantelli). -/
theorem source_summable_probability_convergence_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (h : ∀ ε > 0, (∑' n, P {ω | ε ≤ |X n ω - Y ω|}) < ∞) :
    (∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω - Y ω| < ε) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) := by
  have step : ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |X n ω - Y ω| < ε := by
    intro ε hε
    have h0 := measure_limsup_atTop_eq_zero (h ε hε).ne
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) h0
    simp only [mem_ofPred_eq, not_eventually, not_lt] at hω
    exact mem_limsup_iff_frequently_mem.mpr hω
  refine ⟨step, ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n in atTop, |X n ω - Y ω| < 1/((k:ℝ)+1) :=
    ae_all_iff.mpr fun k => step _ (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).trans hk⟩

/-- Lines 508–510: every sequence converging in probability has an almost surely
convergent subsequence. -/
theorem source_probability_convergence_ae_subsequence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (h : ∀ ε > 0, Tendsto (fun n => P {ω | ε ≤ |X n ω - Y ω|}) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => X (ns k) ω) atTop (𝓝 (Y ω)) := by
  have hm : TendstoInMeasure P X atTop Y :=
    tendstoInMeasure_iff_norm.mpr fun ε hε => by simpa only [Real.norm_eq_abs] using h ε hε
  exact hm.exists_seq_tendsto_ae

/-- Lines 515–517, first part: a measurable `[0,∞]`-valued variable with zero
expectation vanishes almost surely. -/
theorem source_zero_expectation_ae_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (hm : Measurable X) (h : (∫⁻ ω, X ω ∂P) = 0) :
    ∀ᵐ ω ∂P, X ω = 0 :=
  (lintegral_eq_zero_iff hm).mp h

/-- Lines 516–517, second part: finite expectation implies almost sure
finiteness (reusing the accepted Cantelli endpoint). -/
theorem source_finite_expectation_ae_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0∞) (hm : Measurable X) (h : (∫⁻ ω, X ω ∂P) < ∞) :
    ∀ᵐ ω ∂P, X ω < ∞ :=
  source_cantelli_finite_expectation P X hm h

end ProSto.Basics
