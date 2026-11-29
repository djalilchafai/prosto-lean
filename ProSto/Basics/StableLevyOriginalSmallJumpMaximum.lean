import ProSto.Basics.StableLevyOriginalSmallJumpIncrements
import ProSto.Basics.StableLevyOriginalWalkCadlag
import ProSto.Brownian.DonskerDiscreteMaximumMoments

/-! Actual uniform compact-time control of the original small-jump row.
The finite maximum includes one harmless extra increment; it bounds the
actual step walk pointwise, including its exact zero sample-size row.
The L2 Doob estimate is derived from the truncated original iid array. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Brownian ProSto.Martingales

def stableLevyOriginalSmallWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (donskerFloorClock n t),stableLevyOriginalSmallIncrement X μ a ε n k ω

def stableLevyOriginalSmallMaximum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) : Ω → ℝ :=
  donskerDiscreteMaximum (stableLevyOriginalSmallIncrement X μ a ε n) (donskerFloorClock n T)

theorem stableLevyOriginalSmallWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (stableLevyOriginalSmallWalk X μ a ε n t) := Finset.measurable_sum _
      (fun k _ => stableLevyOriginalSmallIncrement_measurable X hm μ a ε n k)

theorem stableLevyOriginalSmallWalk_isCadlag {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) : IsCadlag (fun t => stableLevyOriginalSmallWalk X μ a ε n t ω) :=
  stableLevy_floor_step_isCadlag (fun m => ∑ k ∈ Finset.range m,stableLevyOriginalSmallIncrement X μ a ε n k ω) n

theorem stableLevyOriginalSmallWalk_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (t : ℝ≥0) (ω : Ω) : stableLevyOriginalSmallWalk X μ a ε 0 t ω = 0 := by
  simp [stableLevyOriginalSmallWalk,donskerFloorClock]

theorem stableLevyOriginalSmallWalk_le_maximum {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
    |stableLevyOriginalSmallWalk X μ a ε n t ω| ≤ stableLevyOriginalSmallMaximum X μ a ε n T ω := by
  let k := donskerFloorClock n t
  let F := donskerFloorClock n T
  have hkF : k ≤ F := donskerFloorClock_mono n ht
  by_cases hk : k = 0
  · have hz : stableLevyOriginalSmallWalk X μ a ε n t ω = 0 := by
      change (∑ j ∈ Finset.range k,stableLevyOriginalSmallIncrement X μ a ε n j ω) = 0
      rw [hk,Finset.sum_range_zero]
    rw [hz,abs_zero]
    exact donskerDiscreteMaximum_nonneg _ _ _
  · have he : centeredIncrementPartialSum (stableLevyOriginalSmallIncrement X μ a ε n) (k-1) ω =
        stableLevyOriginalSmallWalk X μ a ε n t ω := by
      simp only [centeredIncrementPartialSum,Finset.sum_apply,stableLevyOriginalSmallWalk]
      rw [show k-1+1 = donskerFloorClock n t by dsimp only [k] at *;omega]
    have hh := doobSource_coordinate_le_maximum
      (fun j ω => |centeredIncrementPartialSum (stableLevyOriginalSmallIncrement X μ a ε n) j ω|) ω (k-1) F (by omega)
    rw [he] at hh
    exact hh

theorem stableLevyOriginalSmallMaximum_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (T : ℝ≥0) :
    MemLp (stableLevyOriginalSmallMaximum X μ a ε n T) 2 P :=
  donskerDiscreteMaximum_memLp P _ (fun k => stableLevyOriginalSmallIncrement_measurable X hm μ a ε n k)
    (fun k => stableLevyOriginalSmallIncrement_memLp P X μ hl a ε hε n k) _

theorem stableLevyOriginalSmallMaximum_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (T : ℝ≥0) :
    (∫ ω,(stableLevyOriginalSmallMaximum X μ a ε n T ω)^2 ∂P) ≤
      4*((donskerFloorClock n T : ℝ)+1)*(∫ x,(stableLevyOriginalSmallTransform a ε n x)^2 ∂μ) := by
  have hh := donskerDiscreteMaximum_second_moment P (stableLevyOriginalSmallIncrement X μ a ε n)
    (fun k => stableLevyOriginalSmallIncrement_measurable X hm μ a ε n k)
    (stableLevyOriginalSmallIncrement_independent P X hi μ a ε n)
    (fun k => stableLevyOriginalSmallIncrement_identDistrib P X μ hl a ε n k)
    (stableLevyOriginalSmallIncrement_memLp P X μ hl a ε hε n 0)
    (stableLevyOriginalSmallIncrement_mean P X μ hl a ε hε n 0) (donskerFloorClock n T)
  exact hh.trans (mul_le_mul_of_nonneg_left (stableLevyOriginalSmallIncrement_variance_le P X hm μ hl a ε n) (by positivity))

theorem stableLevyOriginalSmallMaximum_scaled_second {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ) (hn : 0 < n) (han : 0 < a n) (T : ℝ≥0) :
    (∫ ω,(stableLevyOriginalSmallMaximum X μ a ε n T ω)^2 ∂P) ≤
      4*((T : ℝ)+1)*stableDomainScaledSmallSecondMoment μ a ε n := by
  apply (stableLevyOriginalSmallMaximum_second P X hm μ hi hl a ε hε n T).trans
  have hE : 0 ≤ ∫ x,(stableLevyOriginalSmallTransform a ε n x)^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hF : (donskerFloorClock n T : ℝ)+1 ≤ (n : ℝ)*((T : ℝ)+1) := by
    have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) T.property)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    change (donskerFloorClock n T : ℝ) ≤ (n : ℝ)*(T : ℝ) at hf
    nlinarith
  rw [← stableLevyOriginalSmallTransform_scaled_second μ a n han ε]
  nlinarith [mul_le_mul_of_nonneg_right hF hE]

end ProSto.Basics
