import ProSto.Gaussian.DarmoisSkitovichFiniteDifference

/-! Finite-difference elimination identities. These are algebraic prerequisites;
no local polynomial classification or Gaussian characterization is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichIteratedDifference {A : Type*} [Add A]
    (hs : List A) (f : A → ℝ) : A → ℝ :=
  hs.foldr darmoisSkitovichDifference f

@[simp] theorem darmoisSkitovichIteratedDifference_nil {A : Type*} [Add A]
    (f : A → ℝ) : darmoisSkitovichIteratedDifference [] f = f := rfl

@[simp] theorem darmoisSkitovichIteratedDifference_cons {A : Type*} [Add A]
    (h : A) (hs : List A) (f : A → ℝ) :
    darmoisSkitovichIteratedDifference (h::hs) f =
      darmoisSkitovichDifference h (darmoisSkitovichIteratedDifference hs f) := rfl

@[simp] theorem darmoisSkitovichDifference_zero {A : Type*} [Add A] (h : A) :
    darmoisSkitovichDifference h (0 : A → ℝ) = 0 := by
  funext x
  simp [darmoisSkitovichDifference]

@[simp] theorem darmoisSkitovichIteratedDifference_zero {A : Type*} [Add A]
    (hs : List A) : darmoisSkitovichIteratedDifference hs (0 : A → ℝ) = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp only [darmoisSkitovichIteratedDifference_cons, ih,
      darmoisSkitovichDifference_zero]

theorem darmoisSkitovichIteratedDifference_comm {A : Type*} [AddCommSemigroup A]
    (hs : List A) (h : A) (f : A → ℝ) :
    darmoisSkitovichDifference h (darmoisSkitovichIteratedDifference hs f) =
      darmoisSkitovichIteratedDifference hs (darmoisSkitovichDifference h f) := by
  induction hs with
  | nil => rfl
  | cons k ks ih =>
      simp only [darmoisSkitovichIteratedDifference_cons]
      rw [darmoisSkitovichDifference_comm h k, ih]

theorem darmoisSkitovichIteratedDifference_eq_zero_of_mem
    {A : Type*} [AddCommSemigroup A] (hs : List A) (h : A) (f : A → ℝ)
    (hmem : h ∈ hs) (hz : darmoisSkitovichDifference h f = 0) :
    darmoisSkitovichIteratedDifference hs f = 0 := by
  induction hs with
  | nil => simp at hmem
  | cons k ks ih =>
      rcases List.mem_cons.mp hmem with he | he
      · subst k
        rw [darmoisSkitovichIteratedDifference_cons,
          darmoisSkitovichIteratedDifference_comm, hz,
          darmoisSkitovichIteratedDifference_zero]
      · rw [darmoisSkitovichIteratedDifference_cons, ih he,
          darmoisSkitovichDifference_zero]

theorem darmoisSkitovichIteratedDifference_sum {ι A : Type*} [Add A]
    (hs : List A) (s : Finset ι) (f : ι → A → ℝ) :
    darmoisSkitovichIteratedDifference hs (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, darmoisSkitovichIteratedDifference hs (f i) x := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
      rw [darmoisSkitovichIteratedDifference_cons, ih,
        darmoisSkitovichDifference_finset_sum]
      rfl

theorem darmoisSkitovichIteratedDifference_single_survivor
    {ι A : Type*} [AddCommSemigroup A] (hs : List A) (s : Finset ι)
    (f : ι → A → ℝ) (i : ι) (hi : i ∈ s)
    (hkill : ∀ j ∈ s, j ≠ i → ∃ h ∈ hs, darmoisSkitovichDifference h (f j) = 0) :
    darmoisSkitovichIteratedDifference hs (fun x => ∑ j ∈ s, f j x) =
      darmoisSkitovichIteratedDifference hs (f i) := by
  rw [darmoisSkitovichIteratedDifference_sum]
  funext x
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hji
  obtain ⟨h, hmem, hz⟩ := hkill j hj hji
  exact congrFun (darmoisSkitovichIteratedDifference_eq_zero_of_mem hs h (f j) hmem hz) x

end ProSto.Gaussian
