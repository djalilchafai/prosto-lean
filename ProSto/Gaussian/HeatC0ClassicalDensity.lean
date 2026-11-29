import ProSto.Gaussian.HeatC0UniformCore
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Normed.Group.ZeroAtInfty

/-! Compactly supported smooth tests are dense in the actual C₀ norm. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem heatC0_exists_smooth_compact_approximation {n : ℕ} (f : HeatC0Space n)
    (ε : ℝ) (hε : 0 < ε) : ∃ h : HeatC0Space n,
      ContDiff ℝ ∞ (fun x => h x) ∧ HasCompactSupport (fun x => h x) ∧ ‖h-f‖ < ε := by
  obtain ⟨g,hg,happrox⟩ := (ZeroAtInftyContinuousMap.uniformContinuous f).exists_contDiff_dist_le
    (show 0 < ε/4 by positivity)
  obtain ⟨r,hr⟩ := ZeroAtInftyContinuousMapClass.norm_le f (ε/4) (by positivity)
  let R := max (r+1) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrR : r < R := lt_of_lt_of_le (by linarith : r < r+1) (le_max_left _ _)
  let b : ContDiffBump (0 : HeatGeneratorSpace n) := ⟨R,R+1,hR,by linarith⟩
  have hcont : ContDiff ℝ ∞ (fun x => b x*g x) := b.contDiff.mul hg
  have hcompact : HasCompactSupport (fun x => b x*g x) := b.hasCompactSupport.mul_right
  let h : HeatC0Space n := {
    toFun := fun x => b x*g x
    continuous_toFun := hcont.continuous
    zero_at_infty' := hcompact.is_zero_at_infty }
  refine ⟨h,hcont,hcompact,lt_of_le_of_lt (heatC0_norm_le (by positivity : 0 ≤ ε/2) ?_)
    (by linarith)⟩
  intro x
  change ‖b x*g x-f x‖ ≤ ε/2
  by_cases hx : ‖x‖ ≤ R
  · have hb : b x = 1 := b.one_of_mem_closedBall (by
      change dist x 0 ≤ R
      simpa only [dist_zero_right] using hx)
    rw [hb,one_mul]
    exact (show ‖g x-f x‖ < ε/4 by simpa only [dist_eq_norm] using happrox x).le.trans (by linarith)
  · have htail : ‖f x‖ ≤ ε/4 := (hr x (hrR.trans (lt_of_not_ge hx))).le
    have hb0 : 0 ≤ b x := b.nonneg
    have hb1 : b x ≤ 1 := b.le_one
    have he : b x*g x-f x = b x*(g x-f x)+(b x-1)*f x := by ring
    rw [he]
    calc _ ≤ ‖b x*(g x-f x)‖+‖(b x-1)*f x‖ := norm_add_le _ _
         _ ≤ 1*(ε/4)+1*(ε/4) := by
           apply add_le_add
           · rw [norm_mul]
             apply mul_le_mul
             · simpa only [Real.norm_eq_abs,abs_of_nonneg hb0] using hb1
             · exact (show ‖g x-f x‖ < ε/4 by simpa only [dist_eq_norm] using happrox x).le
             · exact norm_nonneg _
             · positivity
           · rw [norm_mul]
             apply mul_le_mul
             · rw [Real.norm_eq_abs,abs_of_nonpos (by linarith)]
               linarith
             · exact htail
             · exact norm_nonneg _
             · positivity
         _ = _ := by ring

theorem heatC0ClassicalCore_dense (n : ℕ) :
    Dense {f : HeatC0Space n | ContDiff ℝ ∞ (fun x => f x) ∧ HasCompactSupport (fun x => f x)} := by
  apply Metric.dense_iff.mpr
  intro f ε hε
  obtain ⟨h,hcont,hcompact,happrox⟩ := heatC0_exists_smooth_compact_approximation f ε hε
  exact ⟨h,by simpa only [Metric.mem_ball,dist_eq_norm] using happrox,⟨hcont,hcompact⟩⟩

end ProSto.Gaussian
