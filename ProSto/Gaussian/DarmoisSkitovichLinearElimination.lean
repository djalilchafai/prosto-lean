import ProSto.Gaussian.DarmoisSkitovichIteratedDifference

/-! Directional elimination for arbitrary finite real linear arguments.
The coefficients may vanish or have repeated ratios. These are identities,
not a supplied characterization premise for the source theorem. -/
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichArgument (a b : ℝ) (z : ℝ × ℝ) : ℝ := a*z.1+b*z.2

theorem darmoisSkitovichDifference_linear_pullback (a b : ℝ)
    (h : ℝ × ℝ) (f : ℝ → ℝ) :
    darmoisSkitovichDifference h (fun z => f (darmoisSkitovichArgument a b z)) =
      fun z => darmoisSkitovichDifference (darmoisSkitovichArgument a b h) f
        (darmoisSkitovichArgument a b z) := by
  funext z
  dsimp [darmoisSkitovichDifference, darmoisSkitovichArgument]
  rw [show a*(z.1+h.1)+b*(z.2+h.2) = (a*z.1+b*z.2)+(a*h.1+b*h.2) by ring]

theorem darmoisSkitovichIteratedDifference_linear_pullback (a b : ℝ)
    (hs : List (ℝ × ℝ)) (f : ℝ → ℝ) :
    darmoisSkitovichIteratedDifference hs (fun z => f (darmoisSkitovichArgument a b z)) =
      fun z => darmoisSkitovichIteratedDifference (hs.map (darmoisSkitovichArgument a b)) f
        (darmoisSkitovichArgument a b z) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rw [darmoisSkitovichIteratedDifference_cons, ih,
        darmoisSkitovichDifference_linear_pullback]
      rfl

theorem darmoisSkitovich_linear_elimination {ι : Type*}
    (hs : List (ℝ × ℝ)) (s : Finset ι) (a b : ι → ℝ) (f : ι → ℝ → ℝ)
    (i : ι) (hi : i ∈ s)
    (hk : ∀ j ∈ s, j ≠ i → ∃ r : ℝ, (r*b j,-r*a j) ∈ hs) :
    darmoisSkitovichIteratedDifference hs
      (fun z => ∑ j ∈ s, f j (darmoisSkitovichArgument (a j) (b j) z)) =
      fun z => darmoisSkitovichIteratedDifference
        (hs.map (darmoisSkitovichArgument (a i) (b i))) (f i)
        (darmoisSkitovichArgument (a i) (b i) z) := by
  rw [darmoisSkitovichIteratedDifference_single_survivor hs s _ i hi]
  · exact darmoisSkitovichIteratedDifference_linear_pullback _ _ _ _
  · intro j hj hji
    obtain ⟨r, hr⟩ := hk j hj hji
    exact ⟨(r*b j,-r*a j), hr,
      darmoisSkitovichDifference_linear_annihilation (a j) (b j) r (f j)⟩

end ProSto.Gaussian
