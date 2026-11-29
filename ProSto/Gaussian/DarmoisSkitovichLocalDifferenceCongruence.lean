import ProSto.Gaussian.DarmoisSkitovichLocalIteratedDifference

/-! Local equality of functions induces local equality of all actual finite
differences, with increments tending to zero. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichDifference_sub {A : Type*} [Add A]
    (h : A) (f g : A → ℝ) :
    darmoisSkitovichDifference h (f-g) =
      darmoisSkitovichDifference h f - darmoisSkitovichDifference h g := by
  funext x
  simp only [darmoisSkitovichDifference,Pi.sub_apply]
  ring

theorem darmoisSkitovichIteratedDifference_sub {A : Type*} [Add A]
    (hs : List A) (f g : A → ℝ) :
    darmoisSkitovichIteratedDifference hs (f-g) =
      darmoisSkitovichIteratedDifference hs f - darmoisSkitovichIteratedDifference hs g := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rw [darmoisSkitovichIteratedDifference_cons,ih,darmoisSkitovichDifference_sub]
      rfl

theorem darmoisSkitovichIteratedDifference_eventually_congr
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (f g : A → ℝ) (hfg : f =ᶠ[𝓝 (0 : A)] g) (n : ℕ) :
    ∀ᶠ z : A × (Fin n → A) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 =
        darmoisSkitovichIteratedDifference (List.ofFn z.2) g z.1 := by
  have hzero : ∀ᶠ x in 𝓝 (0 : A), (f-g) x = 0 := hfg.mono fun x hx => by
    simp only [Pi.sub_apply,hx,sub_self]
  have hh := darmoisSkitovichIteratedDifference_eventually_zero (f-g) hzero n
  simpa only [darmoisSkitovichIteratedDifference_sub,Pi.sub_apply,sub_eq_zero] using hh

end ProSto.Gaussian
