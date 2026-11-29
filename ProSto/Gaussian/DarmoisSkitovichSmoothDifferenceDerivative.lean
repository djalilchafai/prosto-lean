import ProSto.Gaussian.DarmoisSkitovichIteratedDifference

/-! Differentiation commutes with finite differences of a genuinely
 differentiable function. This analytic prerequisite will be applied after
 smoothing; differentiability is not a source premise on the random variables. -/
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovichDifference_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (h x : ℝ) :
    HasDerivAt (darmoisSkitovichDifference h f)
      (darmoisSkitovichDifference h f' x) x := by
  change HasDerivAt (fun y : ℝ => f (y+h) - f y) (f' (x+h) - f' x) x
  exact ((hf (x+h)).comp_add_const x h).sub (hf x)

theorem darmoisSkitovichIteratedDifference_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hs : List ℝ) (x : ℝ) :
    HasDerivAt (darmoisSkitovichIteratedDifference hs f)
      (darmoisSkitovichIteratedDifference hs f' x) x := by
  induction hs generalizing x with
  | nil => exact hf x
  | cons h hs ih =>
      exact darmoisSkitovichDifference_hasDerivAt _ _ ih h x

theorem darmoisSkitovichIteratedDifference_shift_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hs : List ℝ) (x : ℝ) :
    HasDerivAt (fun h => darmoisSkitovichDifference h
      (darmoisSkitovichIteratedDifference hs f) x)
      (darmoisSkitovichIteratedDifference hs f' x) 0 := by
  have hd : HasDerivAt (darmoisSkitovichIteratedDifference hs f)
      (darmoisSkitovichIteratedDifference hs f' x) (x + 0) := by
    simpa using darmoisSkitovichIteratedDifference_hasDerivAt f f' hf hs x
  change HasDerivAt (fun h : ℝ =>
    darmoisSkitovichIteratedDifference hs f (x+h) -
      darmoisSkitovichIteratedDifference hs f x)
    (darmoisSkitovichIteratedDifference hs f' x) 0
  exact (hd.comp_const_add x 0).sub_const
      (darmoisSkitovichIteratedDifference hs f x)

end ProSto.Gaussian
