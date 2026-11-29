import ProSto.Gaussian.DarmoisSkitovichSmoothDifferenceDerivative
import ProSto.Gaussian.DarmoisSkitovichLocalIteratedDifference

/-! Local finite-difference order drops by one under actual differentiation.
The regularity premise is on this analytic helper, not on the source random
variables; the general moment-free characterization remains separate. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichDifference_order_lowering (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (n : ℕ)
    (hz : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0) :
    ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f' z.1 = 0 := by
  let C : (ℝ × (Fin n → ℝ)) × ℝ → ℝ × (Fin (n+1) → ℝ) :=
    fun w => (w.1.1, Fin.cons w.2 w.1.2)
  have hC : Continuous C := by
    apply Continuous.prodMk continuous_fst.fst
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using continuous_snd
    · simpa only [Fin.cons_succ, Function.comp_def] using
        (continuous_apply j).comp continuous_fst.snd
  have hC0 : C ((0,0),0) = (0,0) := by
    apply Prod.ext
    · rfl
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [C]
  have ht : Tendsto C (𝓝 ((0,0),0)) (𝓝 (0,0)) := by
    simpa only [hC0] using hC.tendsto ((0,0),0)
  have he := ht.eventually hz
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with z hz'
  have hzero : (fun h => darmoisSkitovichDifference h
      (darmoisSkitovichIteratedDifference (List.ofFn z.2) f) z.1) =ᶠ[𝓝 0]
      fun _ => (0 : ℝ) := by
    filter_upwards [hz'] with h hh
    simpa only [C, List.ofFn_cons, darmoisSkitovichIteratedDifference_cons] using hh
  have hd := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  exact (darmoisSkitovichIteratedDifference_shift_hasDerivAt f f' hf
    (List.ofFn z.2) z.1).unique hd

end ProSto.Gaussian
