import ProSto.Brownian.ItoSourceStoppedQuadraticBound
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A continuous-martingale energy maximal inequality is derived by actual
closed-level stopping and bounded optional stopping. This generic stage
uses genuine martingale/compensator hypotheses, subsequently derived for
source integrals; no maximal-bound or hitting-law target is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def sourceItoQuadraticStop {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ)
    (ε b : ℝ) (R : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  min (brownianLevelHittingTime (fun t ω => |M t ω|) ε ω)
    (min (brownianLevelHittingTime A b ω) (R : ℝ≥0∞))

lemma sourceItoQuadraticStop_isStoppingTime
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : StronglyAdapted F M) (hA : StronglyAdapted F A)
    (hMC : ∀ ω, Continuous (fun t => M t ω)) (hAC : ∀ ω, Continuous (fun t => A t ω))
    (ε b : ℝ) (R : ℝ≥0) : IsStoppingTime F (sourceItoQuadraticStop M A ε b R) := by
  have hAbs : Adapted F (fun t ω => |M t ω|) := by
    intro t
    letI : MeasurableSpace Ω := F t
    exact (hM t).measurable.abs
  exact (itoSource_levelHit_isStoppingTime_of_continuous F (fun t ω => |M t ω|)
    hAbs (fun ω => (hMC ω).abs) ε).min
    ((itoSource_levelHit_isStoppingTime_of_continuous F A (fun t => (hA t).measurable) hAC b).min_const R)

lemma sourceItoQuadraticStop_bound {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ)
    (ε b : ℝ) (R : ℝ≥0) (ω : Ω) : sourceItoQuadraticStop M A ε b R ω ≤ R :=
  (min_le_right _ _).trans (min_le_right _ _)

lemma sourceItoQuadraticStop_energy_bound {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ)
    (hAC : ∀ ω, Continuous (fun t => A t ω)) (hMono : ∀ ω, Monotone (fun t => A t ω))
    (hA0 : ∀ ω, A 0 ω=0) (ε : ℝ) {b : ℝ} (hb : 0 < b) (R : ℝ≥0) (ω : Ω) :
    0 ≤ A (sourceItoQuadraticStop M A ε b R ω).toNNReal ω ∧
      A (sourceItoQuadraticStop M A ε b R ω).toNNReal ω ≤ b := by
  have hcap : min (brownianLevelHittingTime A b ω) (R : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have ht := ENNReal.toNNReal_mono hcap
    (show sourceItoQuadraticStop M A ε b R ω ≤ min (brownianLevelHittingTime A b ω) (R : ℝ≥0∞) from min_le_right _ _)
  have hpos := hMono ω (show (0 : ℝ≥0) ≤ (sourceItoQuadraticStop M A ε b R ω).toNNReal from bot_le)
  change A 0 ω ≤ A (sourceItoQuadraticStop M A ε b R ω).toNNReal ω at hpos
  rw [hA0] at hpos
  exact ⟨hpos,(hMono ω ht).trans (itoSource_monotone_levelHit_cap_bound A ω (hAC ω) (hMono ω) (hA0 ω) hb R)⟩

lemma sourceItoQuadraticStop_on_crossing {Ω : Type*} (M A : ℝ≥0 → Ω → ℝ)
    (hMC : ∀ ω, Continuous (fun t => M t ω)) (hAC : ∀ ω, Continuous (fun t => A t ω))
    (hMono : ∀ ω, Monotone (fun t => A t ω)) (hM0 : ∀ ω, M 0 ω=0)
    {ε b : ℝ} (hε : 0 < ε) (R : ℝ≥0) (ω : Ω)
    (hCross : ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω) (hEnergy : A R ω < b) :
    (M (sourceItoQuadraticStop M A ε b R ω).toNNReal ω)^2=ε^2 := by
  have hMR : brownianLevelHittingTime (fun t ω => |M t ω|) ε ω ≤ (R : ℝ≥0∞) :=
    (brownian_hit_le_iff_sup_of_zero (fun t ω => |M t ω|) ε hε.le ω R (hMC ω).abs
      (by rw [hM0,abs_zero])).mpr hCross
  have hAR := itoSource_monotone_before_hit_of_value_lt A ω (hAC ω) (hMono ω) R hEnergy
  have hEq : sourceItoQuadraticStop M A ε b R ω=brownianLevelHittingTime (fun t ω => |M t ω|) ε ω :=
    min_eq_left (le_min (hMR.trans hAR.le) hMR)
  rw [hEq]
  have hfin : brownianLevelHittingTime (fun t ω => |M t ω|) ε ω ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hMR
  have hh := brownianLevelHittingTime_hit (fun t ω => |M t ω|) ε ω (hMC ω).abs hfin
  rw [← sq_abs,hh]

theorem itoSource_continuous_quadratic_before_energy_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ ω, Continuous (fun t => M t ω)) (hAC : ∀ ω, Continuous (fun t => A t ω))
    (hMono : ∀ ω, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (R : ℝ≥0) :
    P {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω ∧ A R ω < b} ≤
      ENNReal.ofReal (b/(ε^2)) := by
  let τ := sourceItoQuadraticStop M A ε b R
  have hτ := sourceItoQuadraticStop_isStoppingTime F M A hM.stronglyAdapted hA hMC hAC ε b R
  obtain ⟨hi,he⟩ := itoSource_stopped_quadratic_integral_bound P F M A hM hA hQ hMC hAC hM0 hA0
    τ hτ R (sourceItoQuadraticStop_bound M A ε b R) b
    (sourceItoQuadraticStop_energy_bound M A hAC hMono hA0 ε hb R)
  have hεsq : 0 < ε^2 := sq_pos_of_pos hε
  have hm := meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)
    ((ENNReal.ofReal_pos.mpr hεsq).ne') ENNReal.ofReal_ne_top
  have hsub : {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω ∧ A R ω < b} ⊆
      {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((M (τ ω).toNNReal ω)^2)} := by
    intro ω hω
    change ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((M (sourceItoQuadraticStop M A ε b R ω).toNNReal ω)^2)
    rw [sourceItoQuadraticStop_on_crossing M A hMC hAC hMono hM0 hε R ω hω.1 hω.2]
  calc
    _ ≤ P {ω | ENNReal.ofReal (ε^2) ≤ ENNReal.ofReal ((M (τ ω).toNNReal ω)^2)} := measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((M (τ ω).toNNReal ω)^2) ∂P)/ENNReal.ofReal (ε^2) := hm
    _ = ENNReal.ofReal (∫ ω, (M (τ ω).toNNReal ω)^2 ∂P)/ENNReal.ofReal (ε^2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    _ ≤ ENNReal.ofReal b/ENNReal.ofReal (ε^2) := ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal he) _
    _ = _ := (ENNReal.ofReal_div_of_pos hεsq).symm

theorem itoSource_continuous_quadratic_maximal_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M A : ℝ≥0 → Ω → ℝ)
    (hM : Martingale M F P) (hA : StronglyAdapted F A)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) F P)
    (hMC : ∀ ω, Continuous (fun t => M t ω)) (hAC : ∀ ω, Continuous (fun t => A t ω))
    (hMono : ∀ ω, Monotone (fun t => A t ω))
    (hM0 : ∀ ω, M 0 ω=0) (hA0 : ∀ ω, A 0 ω=0)
    {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) (R : ℝ≥0) :
    P {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} ≤
      ENNReal.ofReal (b/(ε^2))+P {ω | b ≤ A R ω} := by
  have hsub : {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω} ⊆
      {ω | ε ≤ pathSupremum (B := fun t ω => |M t ω|) R ω ∧ A R ω < b} ∪ {ω | b ≤ A R ω} := by
    intro ω hω
    by_cases he : A R ω < b
    · exact Or.inl ⟨hω,he⟩
    · exact Or.inr (le_of_not_gt he)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (itoSource_continuous_quadratic_before_energy_bound P F M A hM hA hQ hMC hAC
      hMono hM0 hA0 hε hb R) le_rfl))

end
end ProSto.Brownian
