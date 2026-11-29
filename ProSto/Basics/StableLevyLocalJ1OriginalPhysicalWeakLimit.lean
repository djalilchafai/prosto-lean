import ProSto.Basics.StableLevyLocalJ1PhysicalClockFormula

/-! Actual original-space whole-half-line step-walk weak convergence in
physical-time local J1. The clock formula and integral homeomorphism are
proved. This is the step-process companion only: the printed polygonal
interpolation still requires its separate M1 trajectory theorem. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalPhysicalLocalJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyPhysicalLocalJ1Path :=
  ⟨stableLevyOriginalLocalJ1Trajectory X μ a n ω⟩

def stableLevyCanonicalPhysicalLocalJ1Trajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ → ℝ) : StableLevyPhysicalLocalJ1Path :=
  ⟨stableLevyCanonicalLocalJ1Trajectory α p hα hα2 hp0 hp1 z⟩

theorem stableDomain_original_step_half_line_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    TendstoInDistribution (fun n => stableLevyOriginalPhysicalLocalJ1Trajectory X μ a n) atTop
      (stableLevyCanonicalPhysicalLocalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  TendstoInDistribution.continuous_comp stableLevyLocalJ1PhysicalEquiv_continuous
    (stableDomain_original_step_integral_local_J1 P X hm μ hi hl h a ha)

theorem stableDomain_original_space_step_half_line_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    TendstoInDistribution
      (fun n => stableLevyOriginalPhysicalLocalJ1Trajectory X μ (stableDomainIntegerNormalization μ) n) atTop
      (stableLevyCanonicalPhysicalLocalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  stableDomain_original_step_half_line_J1 P X hm μ hi hl h _ (stableDomain_normalization_from_tails μ h)

end ProSto.Basics
