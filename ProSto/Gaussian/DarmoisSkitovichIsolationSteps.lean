import ProSto.Gaussian.DarmoisSkitovichLinearElimination

/-! Explicit small directional increments isolating coordinate0 from distinct
coefficient ratios. This is an algebraic stratum of the general argument;
repeated-ratio grouping and the Gaussian probability argument remain separate. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichIsolationSteps {n : ℕ} (a b : Fin (n+1) → ℝ)
    (h : Fin (n+2) → ℝ) : Fin (n+2) → ℝ × ℝ :=
  Fin.cons (h 0/a 0,0) (Fin.cons (0,h 1/b 0)
    (fun j : Fin n =>
      let r := h j.succ.succ / (a 0*b j.succ-b 0*a j.succ)
      (r*b j.succ,-r*a j.succ)))

theorem darmoisSkitovichIsolationSteps_continuous {n : ℕ}
    (a b : Fin (n+1) → ℝ) : Continuous (darmoisSkitovichIsolationSteps a b) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [darmoisSkitovichIsolationSteps,Fin.cons_zero]
    fun_prop
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [darmoisSkitovichIsolationSteps,Fin.cons_succ,Fin.cons_zero]
      fun_prop
    · simp only [darmoisSkitovichIsolationSteps,Fin.cons_succ]
      fun_prop

theorem darmoisSkitovichIsolationSteps_zero {n : ℕ}
    (a b : Fin (n+1) → ℝ) : darmoisSkitovichIsolationSteps a b 0 = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [darmoisSkitovichIsolationSteps]
  · refine Fin.cases ?_ (fun k => ?_) j <;> simp [darmoisSkitovichIsolationSteps]

theorem darmoisSkitovichIsolationSteps_argument {n : ℕ}
    (a b : Fin (n+1) → ℝ) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (hd : ∀ j : Fin n, a 0*b j.succ-b 0*a j.succ ≠ 0)
    (h : Fin (n+2) → ℝ) (i : Fin (n+2)) :
    darmoisSkitovichArgument (a 0) (b 0) (darmoisSkitovichIsolationSteps a b h i) = h i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [darmoisSkitovichIsolationSteps,Fin.cons_zero,darmoisSkitovichArgument,mul_zero,add_zero]
    field_simp [ha] <;> ring
  · refine Fin.cases ?_ (fun k => ?_) j
    · simp only [darmoisSkitovichIsolationSteps,Fin.cons_succ,Fin.cons_zero,darmoisSkitovichArgument,mul_zero,zero_add]
      simp only [Fin.succ_zero_eq_one]
      field_simp [hb] <;> ring
    · simp only [darmoisSkitovichIsolationSteps,Fin.cons_succ,darmoisSkitovichArgument]
      field_simp [hd k]
      ring

end ProSto.Gaussian
