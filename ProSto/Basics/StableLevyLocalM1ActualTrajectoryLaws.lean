import ProSto.Basics.StableLevyLocalM1MetricSpace
import ProSto.Basics.StableLevyLocalJ1OriginalPhysicalWeakLimit
import ProSto.Basics.StableLevyOriginalPolygonalWalk

/-! Actual original step and literal polygonal trajectories are Borel
random variables in physical-time local M1. The actual step weak limit
follows through the derived continuous J1 bridge; polygonal convergence
requires the separate approximation still to be derived. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLocalM1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyLocalM1Path :=
  ⟨stableLevyOriginalLocalJ1Trajectory X μ a n ω⟩

def stableLevyCanonicalLocalM1Trajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ → ℝ) : StableLevyLocalM1Path :=
  ⟨stableLevyCanonicalLocalJ1Trajectory α p hα hα2 hp0 hp1 z⟩

def stableLevyOriginalPolygonalLocalJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyLocalJ1Path :=
  ⟨fun t => stableLevyOriginalPolygonalWalk X μ a n t ω,
    (stableLevyOriginalPolygonalWalk_continuous X μ a n ω).isCadlag⟩

def stableLevyOriginalPolygonalLocalM1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : StableLevyLocalM1Path :=
  ⟨stableLevyOriginalPolygonalLocalJ1Trajectory X μ a n ω⟩

theorem stableLevyOriginalPolygonalLocalM1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalPolygonalLocalM1Trajectory X μ a n) := by
  apply stableLevyLocalM1PathOfJ1_continuous.measurable.comp
  apply stableLevyLocalJ1PhysicalEquiv_continuous.measurable.comp
  apply stableLevyLocalJ1Path_measurable_of_coordinates
  intro t
  exact stableLevyOriginalPolygonalWalk_measurable X hm μ a n t

theorem stableDomain_original_space_step_half_line_M1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    TendstoInDistribution
      (fun n => stableLevyOriginalLocalM1Trajectory X μ (stableDomainIntegerNormalization μ) n) atTop
      (stableLevyCanonicalLocalM1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  TendstoInDistribution.continuous_comp (g := stableLevyLocalM1PathOfJ1) stableLevyLocalM1PathOfJ1_continuous
    (stableDomain_original_space_step_half_line_J1 P X hm μ hi hl h)

end ProSto.Basics
