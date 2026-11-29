import ProSto.Basics.StableLevyOriginalWalkMarginals
import ProSto.Brownian.DonskerPolygonal

/-! The actual printed polygonal walk with the corrected stable-domain
normalization and linear canonical compensation. Lean X k is the source
X_(k+1). This continuous interpolation is kept distinct from the step walk:
its trajectory limit, if proved, requires M1 rather than J1 for jumps. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalPolygonalWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ProSto.Brownian.donskerPolygonal (fun k => X k ω) ((n : ℝ≥0)*t)/a n-
    ((n : ℝ)*(t : ℝ))*stableDomainContinuousCenteringMean μ a n

def stableLevyOriginalFraction (n : ℕ) (t : ℝ≥0) : ℝ :=
  (n : ℝ)*(t : ℝ)-ProSto.Brownian.donskerFloorClock n t

theorem stableLevyOriginalFraction_bounds (n : ℕ) (t : ℝ≥0) :
    0 ≤ stableLevyOriginalFraction n t ∧ stableLevyOriginalFraction n t ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.property))
  · have hh := (Nat.lt_floor_add_one ((n : ℝ)*(t : ℝ))).le
    dsimp only [stableLevyOriginalFraction,ProSto.Brownian.donskerFloorClock]
    linarith

theorem stableLevyOriginalPolygonalWalk_sub_step {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    stableLevyOriginalPolygonalWalk X μ a n t ω-stableLevyOriginalWalk X μ a n t ω =
      stableLevyOriginalFraction n t*(X (ProSto.Brownian.donskerFloorClock n t) ω/a n-
        stableDomainContinuousCenteringMean μ a n) := by
  simp only [stableLevyOriginalPolygonalWalk,stableLevyOriginalWalk,stableLevyOriginalFraction,
    ProSto.Brownian.donskerPolygonal,ProSto.Brownian.donskerFloorClock,NNReal.coe_mul,NNReal.coe_natCast]
  ring

theorem stableLevyOriginalPolygonalWalk_continuous {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    Continuous (fun t => stableLevyOriginalPolygonalWalk X μ a n t ω) :=
  (((ProSto.Brownian.donskerPolygonal_continuous _).comp (continuous_const.mul continuous_id)).div_const _).sub
    ((continuous_const.mul NNReal.continuous_coe).mul_const _)

theorem stableLevyOriginalPolygonalWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) : Measurable (stableLevyOriginalPolygonalWalk X μ a n t) := by
  unfold stableLevyOriginalPolygonalWalk ProSto.Brownian.donskerPolygonal
  exact (((Finset.measurable_sum _ (fun k _ => hm k)).add ((hm _).const_mul _)).div_const _).sub_const _

theorem stableLevyOriginalPolygonalWalk_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    stableLevyOriginalPolygonalWalk X μ a 0 t ω = 0 := by
  simp [stableLevyOriginalPolygonalWalk,ProSto.Brownian.donskerPolygonal]

end ProSto.Basics
