import ProSto.Brownian.BrownianNowhereDifferentiableGrid
import ProSto.Brownian.BrownianNowhereDifferentiableTripleBound
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! Actual three adjacent grid increments of the original Brownian process,
with their genuine independent Gaussian laws and derived cubic event bound. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def brownianNowhereIncrement {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (m k : ℕ) (i : Fin 3) (ω : Ω) : ℝ :=
  B (brownianNowhereClock m k i.succ) ω-B (brownianNowhereClock m k i.castSucc) ω

def brownianNowhereTripleEvent {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (C m k : ℕ) : Set Ω :=
  {ω | ∀ i : Fin 3, |brownianNowhereIncrement B m k i ω|≤8*(C : ℝ)*brownianNowhereMesh m}

lemma brownianNowhere_grid_triple_probability
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P)
    (C m k : ℕ) :
    P.real (brownianNowhereTripleEvent B C m k)≤(16*(C : ℝ)*(1/2 : ℝ)^m)^3 := by
  have hiY : iIndepFun (brownianNowhereIncrement B m k) P :=
    hi 3 (brownianNowhereClock m k) (brownianNowhereClock_monotone m k)
  have hlY (i : Fin 3) : HasLaw (brownianNowhereIncrement B m k i) (gaussianReal 0 (brownianNowhereMesh m)) P := by
    have h := hl (brownianNowhereClock m k i.castSucc) (brownianNowhereClock m k i.succ)
      (brownianNowhereClock_monotone m k (Fin.castSucc_le_succ i))
    rw [brownianNowhereClock_gap] at h
    exact h
  have h := brownianNowhere_independent_triple_bound P _ hiY _ (brownianNowhereMesh_pos m) hlY
    (8*(C : ℝ)) (by positivity)
  rw [brownianNowhereMesh_sqrt] at h
  change P.real {ω | ∀ i : Fin 3, |brownianNowhereIncrement B m k i ω|≤8*(C : ℝ)*brownianNowhereMesh m}≤_
  convert h using 1 <;> ring

end ProSto.Brownian
