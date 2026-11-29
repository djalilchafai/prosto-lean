import ProSto.Poisson.InsurancePoissonRuinLadderStrongRestart

/-! The actual positive crossing functional, including capital zero and
paths which never cross. Crossing times are not silently totalized. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def insuranceRuinLadderFirstCrossing {Ω : Type*} (Z : ℕ → Ω → ℝ) (c : ℝ) :
    Ω → WithTop ℕ := hittingAfter (insuranceRuinLadderSum Z) (Ioi c) 1

theorem insuranceRuinLadderFirstCrossing_isStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (c : ℝ) :
    IsStoppingTime (insuranceRuinLadderFiltration Z hZ) (insuranceRuinLadderFirstCrossing Z c) :=
  (insuranceRuinLadderSum_adapted Z hZ).isStoppingTime_hittingAfter measurableSet_Ioi

theorem insuranceRuinLadderFirstCrossing_ne_top_iff {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (c : ℝ) (hc : 0 ≤ c) (ω : Ω) :
    insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤ ↔ ∃ n, c < insuranceRuinLadderSum Z n ω := by
  simp only [insuranceRuinLadderFirstCrossing,ne_eq,hittingAfter_eq_top_iff,not_forall,not_not,mem_Ioi]
  constructor
  · rintro ⟨n,_,hn⟩
    exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩
    refine ⟨n,?_,hn⟩
    by_contra h
    have : n = 0 := by omega
    subst n
    simpa [insuranceRuinLadderSum] using hn.not_ge hc

theorem insuranceRuinLadderFirstCrossing_positive_overshoot {Ω : Type*}
    (Z : ℕ → Ω → ℝ) (c : ℝ) (ω : Ω)
    (hf : insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) :
    c < insuranceRuinLadderSum Z (insuranceRuinLadderFirstCrossing Z c ω).untopA ω :=
  hittingAfter_mem_set_of_ne_top hf

/-- The first crossing of a real sequence is a measurable functional of that
sequence, so the stopped future law transports the actual crossing law. -/
theorem insuranceRuinLadder_crossing_functional_measurable (c : ℝ) :
    Measurable (fun u : ℕ → ℝ => insuranceRuinLadderFirstCrossing (fun i v => v i) c u) :=
  (insuranceRuinLadderFirstCrossing_isStoppingTime (fun i (v : ℕ → ℝ) => v i)
    (fun i => measurable_pi_apply i) c).measurable'

theorem insuranceRuinLadderStoppedTail_crossing_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) (c : ℝ) :
    IdentDistrib (fun ω => insuranceRuinLadderFirstCrossing
        (fun i (u : ℕ → ℝ) => u i) c (insuranceRuinLadderStoppedTail Z τ ω))
      (insuranceRuinLadderFirstCrossing Z c) P P := by
  exact (insuranceRuinLadderStoppedTail_law P Z hZ hi heq τ hτ hfin).comp
    (insuranceRuinLadder_crossing_functional_measurable c)

end ProSto.Poisson
