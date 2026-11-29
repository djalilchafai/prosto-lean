import ProSto.Basics.StableLevyM1NormalizedPolygonStepBound
import ProSto.Basics.StableLevyLocalM1ActualTrajectoryLaws

/-! Exact centering and scaling identities for the original step and
literal polygonal walks. Their row compensation is the actual canonical
bounded-centering mean, with no moment or trajectory assumption. -/
open MeasureTheory Set Filter Function
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyM1_donsker_affine_increments (w : ℕ → ℝ) (b c : ℝ) (t : ℝ≥0) :
    ProSto.Brownian.donskerPolygonal (fun k => b*w k+c) t =
      b*ProSto.Brownian.donskerPolygonal w t+(t : ℝ)*c := by
  simp only [ProSto.Brownian.donskerPolygonal,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

def stableLevyM1OriginalCenteredIncrement {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
  X k ω/a n-stableDomainContinuousCenteringMean μ a n

theorem stableLevyM1OriginalCenteredIncrement_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    (∑ k ∈ Finset.range (ProSto.Brownian.donskerFloorClock n t),stableLevyM1OriginalCenteredIncrement X μ a n ω k) =
      stableLevyOriginalWalk X μ a n t ω := by
  simp only [stableLevyM1OriginalCenteredIncrement,stableLevyOriginalWalk,Finset.sum_sub_distrib,Finset.sum_div,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem stableLevyM1OriginalCenteredIncrement_polygon {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    ProSto.Brownian.donskerPolygonal (stableLevyM1OriginalCenteredIncrement X μ a n ω) ((n : ℝ≥0)*t) =
      stableLevyOriginalPolygonalWalk X μ a n t ω := by
  have he : stableLevyM1OriginalCenteredIncrement X μ a n ω =
      fun k => (1/a n)*X k ω+(-stableDomainContinuousCenteringMean μ a n) := by
    funext k
    unfold stableLevyM1OriginalCenteredIncrement
    ring
  rw [he,stableLevyM1_donsker_affine_increments]
  unfold stableLevyOriginalPolygonalWalk
  simp only [NNReal.coe_mul,NNReal.coe_natCast]
  ring

end ProSto.Basics
