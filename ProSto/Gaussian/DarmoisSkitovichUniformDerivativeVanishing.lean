import ProSto.Gaussian.DarmoisSkitovichSmoothDerivativeVanishing

/-! Pointwise differentiation of a full small-increment equation keeps its
spatial domain. This avoids losing a common interval under mollification. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_smooth_derivative_at (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (d : ℝ) (hd : 0 < d) (x : ℝ)
    (hz : ∀ h : Fin n → ℝ, (∀ i, |h i| < d) →
      darmoisSkitovichIteratedDifference (List.ofFn h) f x = 0) :
    iteratedDeriv n f x = 0 := by
  induction n generalizing f with
  | zero =>
      simpa only [List.ofFn_zero, darmoisSkitovichIteratedDifference_nil,
        iteratedDeriv_zero] using hz (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | succ n ih =>
      have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
      have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
      have hzero (h : Fin n → ℝ) (hh : ∀ i, |h i| < d) :
          darmoisSkitovichIteratedDifference (List.ofFn h) (deriv f) x = 0 := by
        have he : (fun r => darmoisSkitovichDifference r
            (darmoisSkitovichIteratedDifference (List.ofFn h) f) x) =ᶠ[𝓝 0]
            fun _ => (0:ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd] with r hr
          have hr' : |r| < d := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
          have hbound : ∀ i : Fin (n+1), |(Fin.cons r h : Fin (n+1) → ℝ) i| < d := by
            refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
            · simpa using hr'
            · simpa using hh
          simpa only [List.ofFn_cons, darmoisSkitovichIteratedDifference_cons] using
            hz (Fin.cons r h) hbound
        have hconst := (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he
        exact (darmoisSkitovichIteratedDifference_shift_hasDerivAt f (deriv f)
          (fun y => (hdiff y).hasDerivAt) (List.ofFn h) x).unique hconst
      simpa only [iteratedDeriv_succ'] using ih (deriv f) hf' hzero

end ProSto.Gaussian
