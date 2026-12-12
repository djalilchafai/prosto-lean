import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Splitting a finite marginal sum at a deterministic time.
The unrestricted/transient terms have uniformly small total mass. -/
open Filter
open scoped Topology
namespace ProSto.Markov
variable {E : Type*} [Fintype E]

theorem finite_class_mixture_limit_estimate (R : Set E) [DecidablePred (· ∈ R)]
    (w h : ℕ → E → ℝ) (g : E → ℝ) (v : ℕ → ℝ) (L : ℝ)
    (pos : ∀ m z, 0 ≤ w m z) (bound : ∀ n z, 0 ≤ h n z ∧ h n z ≤ 1)
    (rec : ∀ z ∈ R, Tendsto (fun n => h n z) atTop (𝓝 (g z)))
    (zero : ∀ z ∉ R, g z=0)
    (outside : Tendsto (fun m => ∑ z, if z ∈ R then 0 else w m z) atTop (𝓝 0))
    (classes : Tendsto (fun m => ∑ z, w m z*g z) atTop (𝓝 L))
    (semigroup : ∀ m n, v (m+n) = ∑ z, w m z*h n z) : Tendsto v atTop (𝓝 L) := by
  let D m n := ∑ z, if z∈R then w m z * |h n z-g z| else 0
  let T m := ∑ z, if z ∈ R then 0 else w m z
  let c m := ∑ z, w m z*g z
  have van m : Tendsto (D m) atTop (𝓝 0) := by
    have cell (z : E) : Tendsto (fun n => if z∈R then w m z * |h n z-g z| else 0) atTop (𝓝 0) := by
      by_cases hz : z∈R
      · simpa only [ite_eq_left hz,sub_self,abs_zero,mul_zero] using
          (tendsto_const_nhds (x:=w m z)).mul ((rec z hz).sub_const (g z)).abs
      · simp only [ite_eq_right hz];exact tendsto_const_nhds
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun z _ => cell z)
  have estimate m n : |v (m+n)-c m| ≤ D m n + T m := by
    rw [semigroup]
    change |(∑ z,w m z*h n z)-(∑ z,w m z*g z)| ≤ (∑ z,_) + (∑ z,_)
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [←mul_sub,abs_mul,abs_of_nonneg (pos m z)]
    by_cases hz : z∈R
    · simp [hz]
    · simpa only [ite_eq_right hz,zero z hz,sub_zero,abs_of_nonneg (bound n z).1,zero_add] using
        (mul_le_mul_of_nonneg_left (bound n z).2 (pos m z)).trans_eq (mul_one _)
  apply Metric.tendsto_atTop.mpr
  intro ε he
  have both : Tendsto (fun m => T m + |c m - L|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,add_zero] using outside.add (classes.sub_const L).abs
  obtain ⟨m,hm⟩ := eventually_atTop.mp (both.eventually_lt_const (half_pos he))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((van m).eventually_lt_const (half_pos he))
  refine ⟨m+N,fun n hn => ?_⟩
  have add : m + (n-m)=n := by omega
  have e := estimate m (n-m)
  rw [add] at e
  have triangle := abs_sub_le (v n) (c m) L
  have sm := hm m le_rfl
  have sn := hN (n-m) (by omega)
  rw [Real.dist_eq]
  linarith

end ProSto.Markov
