import ProSto.Basics.ConvergenceRelationsFull
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The course's convergence diagram and its proof in `ch-rappels.tex` lines 268–346. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Hölder's probability-space moment comparison at the actual error X−Z,
including the endpoint p=q where no finite auxiliary exponent is needed. -/
theorem source_convergence_holder_display (X Z : Ω → ℝ) (hx : Measurable X) (hz : Measurable Z)
    {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    let E := fun ω => (‖X ω - Z ω‖₊ : ℝ≥0∞)
    ((∫⁻ ω, E ω ^ p ∂P) ^ (1/p) ≤ (∫⁻ ω, E ω ^ q ∂P) ^ (1/q)) ∧
    (∀ r : ℝ, p < q → 1/p = 1/q + 1/r →
      ((∫⁻ ω, E ω ^ p ∂P) ^ (1/p) ≤ (∫⁻ ω, E ω ^ q ∂P) ^ (1/q) *
        (∫⁻ _ : Ω, (1 : ℝ≥0∞) ^ r ∂P) ^ (1/r)) ∧
        (∫⁻ _ : Ω, (1 : ℝ≥0∞) ^ r ∂P) ^ (1/r) = 1) := by
  intro E
  have hm : AEMeasurable E P := (hx.sub hz).aemeasurable.enorm
  have hpos := zero_lt_one.trans_le hp
  exact ⟨probability_lintegral_rpow_le P E hm hpos hpq, fun r hlt hr =>
    ⟨probability_lintegral_rpow_le_of_lt P E hm hpos hlt hr, probability_constant_r_moment P r⟩⟩

/-- The source Markov bound with threshold ε and absolute error of the
original pair of random variables. -/
theorem source_convergence_markov_display (X Z : Ω → ℝ) (hx : Measurable X) (hz : Measurable Z)
    {p : ℝ} (hp : 0 < p) (ε : ℝ≥0) (hε : 0 < ε) :
    P {ω | (ε:ℝ) ≤ |X ω-Z ω|} ≤
      (∫⁻ ω, ((‖X ω - Z ω‖₊ ^ p : ℝ≥0) : ℝ≥0∞) ∂P) / (ε ^ p : ℝ≥0) := by
  exact markov_moment_bound P (fun ω => ‖X ω-Z ω‖₊) (hx.sub hz).nnnorm hp ε hε

omit [MeasurableSpace Ω] in
/-- The source event identity uses all positive integers as reciprocal tolerances. -/
theorem source_convergence_reciprocal_events (X : ℕ → Ω → ℝ) (Z : Ω → ℝ) :
    {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))} =
      ⋂ k : ℕ, ⋃ m : ℕ, {ω | ∀ n ≥ m, |X n ω - Z ω| ≤ 1/((k:ℝ)+1)} := by
  ext ω
  simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
  constructor
  · intro h k
    have he := (Metric.tendsto_nhds.mp h (1/((k:ℝ)+1)) (by positivity)).mono
      (fun n hn => by simpa only [Real.dist_eq] using hn.le)
    exact eventually_atTop.mp he
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m,hm⟩ := h k
    exact eventually_atTop.mpr ⟨m,fun n hn => by
      rw [Real.dist_eq]
      exact (hm n hn).trans_lt hk⟩

/-- The fixed-tolerance eventual intersection has a full-measure increasing union.
Its measures tend to one, as do the individual tolerance events, hence their liminf
is one. -/
theorem source_convergence_tail_event_probabilities (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hz : Measurable Z)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) (k : ℕ) :
    let a := 1/((k:ℝ)+1)
    let A := fun m => {ω | ∀ n ≥ m, |X n ω - Z ω| ≤ a}
    let B := fun n => {ω | |X n ω - Z ω| ≤ a}
    P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))} = 1 ∧
      P (⋃ m, A m) = 1 ∧ Tendsto (fun m => P (A m)) atTop (𝓝 1) ∧
      liminf (fun n => P (B n)) atTop = 1 := by
  intro a A B
  have hY n : Measurable (fun ω => X n ω - Z ω) := (hm n).sub hz
  have hzero : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω - Z ω) atTop (𝓝 0) :=
    ha.mono fun ω ht => by simpa using ht.sub_const (Z ω)
  have hp : 0 < a := by dsimp [a]; positivity
  have hA : Tendsto (fun m => P (A m)) atTop (𝓝 1) :=
    almostSure_tail_intersection_probability_tendsto_one P _ hY hzero a hp
  have hB : Tendsto (fun n => P (B n)) atTop (𝓝 1) :=
    almostSure_tolerance_event_probability_tendsto_one P _ hY hzero a hp
  have hone {s : Set Ω} (hs : s ∈ ae P) : P s = 1 :=
    (measure_congr (ae_eq_univ.mpr (ae_iff.mp hs))).trans (measure_univ : P univ = 1)
  have hbase : P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))} = 1 := by
    apply hone
    exact ha
  refine ⟨hbase,?_,hA,hB.liminf_eq⟩
  apply hone
  filter_upwards [ha] with ω hω
  have hr : ω ∈ {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))} := hω
  rw [source_convergence_reciprocal_events] at hr
  exact mem_iInter.mp hr k

/-- Exact near/far split of the tested expectation, and the printed bound at the
same threshold and modulus tolerance. -/
theorem source_convergence_near_far_display (X Z : Ω → ℝ)
    (hx : Measurable X) (hz : Measurable Z) (f : ℝ →ᵇ ℝ) {δ η : ℝ}
    (_hd : 0 < δ) (he : 0 ≤ η) (hu : ∀ x y, |x-y| ≤ δ → |f x-f y| ≤ η) :
    let A := {ω | |X ω-Z ω| < δ}
    let B := {ω | δ ≤ |X ω-Z ω|}
    let H := fun ω => |f (X ω) - f (Z ω)|
    |(∫ ω, f (X ω) ∂P) - ∫ ω, f (Z ω) ∂P| ≤ ∫ ω, H ω ∂P ∧
      (∫ ω, H ω ∂P) = (∫ ω in A, H ω ∂P) + ∫ ω in B, H ω ∂P ∧
      (∫ ω, H ω ∂P) ≤ η + 2*‖f‖*P.real B := by
  intro A B H
  have hxI : Integrable (fun ω => f (X ω)) P := Integrable.of_bound
    ((f.continuous.measurable.comp hx).aestronglyMeasurable) ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm (X ω))
  have hzI : Integrable (fun ω => f (Z ω)) P := Integrable.of_bound
    ((f.continuous.measurable.comp hz).aestronglyMeasurable) ‖f‖ (Eventually.of_forall fun ω => f.norm_coe_le_norm (Z ω))
  have hI : Integrable H P := (hxI.sub hzI).abs
  have hm : MeasurableSet A := measurableSet_lt ((hx.sub hz).abs) measurable_const
  have hB : B = Aᶜ := by ext ω; simp [A,B,not_lt]
  have hsplit : (∫ ω, H ω ∂P) = (∫ ω in A, H ω ∂P) + ∫ ω in B, H ω ∂P := by
    rw [hB, integral_add_compl hm hI]
  refine ⟨?_,hsplit,?_⟩
  · rw [← integral_sub hxI hzI]
    simpa only [H,Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun ω => f (X ω)-f (Z ω))
  · rw [hsplit]
    have hNear : (∫ ω in A, H ω ∂P) ≤ η := by
      have h := setIntegral_mono_on hI.integrableOn (integrable_const η).integrableOn hm
        (fun ω hw => hu _ _ (le_of_lt hw))
      rw [setIntegral_const] at h
      exact h.trans (by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_right (measureReal_le_one (μ := P) (s := A)) he)
    have hFar : (∫ ω in B, H ω ∂P) ≤ 2*‖f‖*P.real B := by
      have hh (ω : Ω) (_ : ω ∈ B) : H ω ≤ 2*‖f‖ := by
        calc H ω ≤ |f (X ω)| + |f (Z ω)| := abs_sub _ _
             _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
             _ = 2*‖f‖ := (two_mul _).symm
      have h := setIntegral_mono_on hI.integrableOn (integrable_const (2*‖f‖)).integrableOn (hB ▸ hm.compl) hh
      simpa only [setIntegral_const,smul_eq_mul,mul_comm (P.real B)] using h
    exact add_le_add hNear hFar

/-- The independent dominated-convergence shortcut applied to each bounded
continuous test directly proves weak convergence on the actual probability space. -/
theorem source_ae_to_law_by_domination (X : ℕ → Ω → ℝ) (Z : Ω → ℝ)
    (hm : ∀ n, AEMeasurable (X n) P) (hz : AEMeasurable Z P)
    (ha : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    TendstoInDistribution X atTop Z (fun _ => P) P := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm hz).mpr
  intro f
  exact tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp_aemeasurable (hm n)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => f.norm_coe_le_norm _)
    (ha.mono fun ω ht => (f.continuous.tendsto _).comp ht)

end ProSto.Basics
