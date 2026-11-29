import ProSto.Brownian.DonskerRampWeights
import ProSto.Brownian.DonskerWeightedFourthMoment
import ProSto.Brownian.DonskerPathSpace

/-! Uniform fourth moments for increments of the actual interpolated walk
with bounded centered independent increments. The exact ramp weights have
sum `n(t-s)` and lie in `[0,1]`; no moment of untruncated increments above
two is required anywhere this stage is later applied. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

theorem donsker_bounded_increment_fourth_ordered {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hc : ∀ k, (∫ ω, X k ω ∂P) = 0) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |X k ω| ≤ B) (v : ℝ) (hv : 0 < v)
    (n : ℕ) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, (donskerWalk X v n t ω - donskerWalk X v n s ω)^4 ∂P) ≤
      (3*B^4/v^2)*((t : ℝ)-(s : ℝ))^2 := by
  by_cases hn0 : n=0
  · subst n
    simp only [donskerWalk_zero_index, sub_self, zero_pow (by decide : (4 : ℕ) ≠ 0), integral_zero]
    positivity
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let T : ℝ≥0 := (n : ℝ≥0)*t
  let S : ℝ≥0 := (n : ℝ≥0)*s
  let N : ℕ := ⌊(T : ℝ)⌋₊+1
  let a : ℕ → ℝ := fun k => donskerRamp T k - donskerRamp S k
  have hST : S ≤ T := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  have hSN : ⌊(S : ℝ)⌋₊+1 ≤ N := Nat.succ_le_succ (Nat.floor_mono hST)
  have ha0 (k : ℕ) : 0 ≤ a k := sub_nonneg.mpr (donskerRamp_mono k hST)
  have ha1 (k : ℕ) : a k ≤ 1 := by
    dsimp only [a]
    linarith [donskerRamp_le_one T k, donskerRamp_nonneg S k]
  have hasum : (∑ k ∈ Finset.range N, a k) = (n : ℝ)*((t : ℝ)-(s : ℝ)) := by
    dsimp only [a]
    rw [Finset.sum_sub_distrib, donskerRamp_sum T N le_rfl, donskerRamp_sum S N hSN]
    dsimp only [T, S]
    push_cast
    ring
  have hA0 : 0 ≤ ∑ k ∈ Finset.range N, (a k)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hA : (∑ k ∈ Finset.range N, (a k)^2) ≤ (n : ℝ)*((t : ℝ)-(s : ℝ)) := by
    rw [← hasum]
    apply Finset.sum_le_sum
    intro k hk
    nlinarith [ha0 k, ha1 k]
  have hA2 := (sq_le_sq₀ hA0 (mul_nonneg hn.le (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)))).mpr hA
  have he (ω : Ω) : donskerWalk X v n t ω - donskerWalk X v n s ω =
      (∑ k ∈ Finset.range N, a k*X k ω) / Real.sqrt ((n : ℝ)*v) := by
    unfold donskerWalk
    rw [← sub_div, donskerPolygonal_eq_ramp_sum (fun k => X k ω) T N le_rfl,
      donskerPolygonal_eq_ramp_sum (fun k => X k ω) S N hSN, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact (sub_mul _ _ _).symm
  have hmoment := (donsker_weighted_fourth_moment P X hm hi hc B hB0 hB a N).2
  have hsqrt : (Real.sqrt ((n : ℝ)*v))^4 = ((n : ℝ)*v)^2 := by
    rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, Real.sq_sqrt (mul_nonneg hn.le hv.le)]
  calc
    (∫ ω, (donskerWalk X v n t ω - donskerWalk X v n s ω)^4 ∂P) =
        (∫ ω, (∑ k ∈ Finset.range N, a k*X k ω)^4 ∂P) / ((n : ℝ)*v)^2 := by
      simp_rw [he, div_pow, hsqrt]
      exact integral_div _ _
    _ ≤ (3*B^4*(∑ k ∈ Finset.range N, (a k)^2)^2) / ((n : ℝ)*v)^2 :=
      div_le_div_of_nonneg_right hmoment (sq_nonneg _)
    _ ≤ (3*B^4*((n : ℝ)*((t : ℝ)-(s : ℝ)))^2) / ((n : ℝ)*v)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (by positivity)) (sq_nonneg _)
    _ = (3*B^4/v^2)*((t : ℝ)-(s : ℝ))^2 := by
      field_simp [hn.ne', hv.ne']
      <;> ring

end ProSto.Brownian
