import ProSto.Basics.StableLevyOriginalSmallJumpMaximum
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual compact-time small-jump probabilities on the original iid
space. The vanishing cutoff bound follows from the derived truncated
moments and finite-horizon Doob estimate, not an assumed tightness or
Lindeberg interface. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Brownian

def stableLevyOriginalSmallBadEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) (r : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0,t ≤ T ∧ r < |stableLevyOriginalSmallWalk X μ a ε n t ω|}

theorem stableLevyOriginalSmallBadEvent_probability_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 0 < n) (han : 0 < a n) (T : ℝ≥0) (r : ℝ) (hr : 0 < r) :
    P (stableLevyOriginalSmallBadEvent X μ a ε n T r) ≤
      ENNReal.ofReal ((4*((T : ℝ)+1)*stableDomainScaledSmallSecondMoment μ a ε n)/(r^2)) := by
  let M := stableLevyOriginalSmallMaximum X μ a ε n T
  have hM : Measurable M := donskerDiscreteMaximum_measurable _
    (fun k => stableLevyOriginalSmallIncrement_measurable X hm μ a ε n k) _
  have hM2 : Integrable (fun ω => (M ω)^2) P :=
    (stableLevyOriginalSmallMaximum_memLp P X hm μ hl a ε hε n T).integrable_sq
  have hSub : stableLevyOriginalSmallBadEvent X μ a ε n T r ⊆
      {ω | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((M ω)^2)} := by
    rintro ω ⟨t,ht,hcross⟩
    have hbound := stableLevyOriginalSmallWalk_le_maximum X μ a ε n T t ht ω
    have hMr : r ≤ M ω := hcross.le.trans hbound
    have hMnonneg : 0 ≤ M ω := hr.le.trans hMr
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hMark := meas_ge_le_lintegral_div (μ := P) (ENNReal.measurable_ofReal.comp (hM.pow_const 2)).aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr))) ENNReal.ofReal_ne_top
  calc
    _ ≤ P {ω | ENNReal.ofReal (r^2) ≤ ENNReal.ofReal ((M ω)^2)} := measure_mono hSub
    _ ≤ (∫⁻ ω,ENNReal.ofReal ((M ω)^2) ∂P)/ENNReal.ofReal (r^2) := hMark
    _ = ENNReal.ofReal ((∫ ω,(M ω)^2 ∂P)/(r^2)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hM2 (Eventually.of_forall (fun ω => sq_nonneg (M ω))),
        ENNReal.ofReal_div_of_pos (sq_pos_of_pos hr)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (stableLevyOriginalSmallMaximum_scaled_second P X hm μ hi hl a ε hε n hn han T) (sq_nonneg r))

theorem stableLevyOriginalSmallBadEvent_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) :
    stableLevyOriginalSmallBadEvent X μ a ε 0 T r = ∅ := by
  ext ω
  simp only [stableLevyOriginalSmallBadEvent,Set.mem_setOf_eq,stableLevyOriginalSmallWalk_zero_row,abs_zero,Set.mem_empty_iff_false]
  exact ⟨fun ⟨t,ht,hcross⟩ => (not_lt.mpr hr) hcross,False.elim⟩

theorem stableLevy_original_small_jump_probability_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (T : ℝ≥0) (r η : ℝ) (hr : 0 < r) (hη : 0 < η) :
    ∃ ε₀ : ℝ,0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε : ℝ,0 < ε → ε ≤ ε₀ →
      ∀ᶠ n : ℕ in atTop,P (stableLevyOriginalSmallBadEvent X μ a ε n T r) ≤ ENNReal.ofReal η := by
  let E := η*r^2/(4*((T : ℝ)+1))
  have hE : 0 < E := by dsimp [E];positivity
  obtain ⟨ε₀,hε₀,hε₀1,hsmall⟩ := stableDomain_small_jump_second_moment_uniform μ h a ha E hE
  refine ⟨ε₀,hε₀,hε₀1,fun ε hε hεε₀ => ?_⟩
  filter_upwards [hsmall ε hε hεε₀,eventually_gt_atTop (0 : ℕ)] with n hn hn0
  apply (stableLevyOriginalSmallBadEvent_probability_bound P X hm μ hi hl a ε hε.le n hn0 (ha.positive n) T r hr).trans
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  have hfactor : 0 ≤ 4*((T : ℝ)+1) := by positivity
  have hb := mul_le_mul_of_nonneg_left hn hfactor
  have he : 4*((T : ℝ)+1)*E = η*r^2 := by dsimp only [E];field_simp
  exact hb.trans_eq he

end ProSto.Basics
