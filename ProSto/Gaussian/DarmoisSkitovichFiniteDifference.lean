import ProSto.Gaussian.DarmoisSkitovichLogModulusRegularity

/-! Algebraic finite differences for the source characterization. These
identities do not supply a polynomial/Gaussian characterization contract.
In particular the directional annihilation is an identity of the actual
linear argument, including zero coefficients. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichDifference {A : Type*} [Add A]
    (h : A) (f : A → ℝ) (x : A) : ℝ := f (x+h) - f x

theorem darmoisSkitovichDifference_add {A : Type*} [Add A]
    (h : A) (f g : A → ℝ) :
    darmoisSkitovichDifference h (f+g) =
      darmoisSkitovichDifference h f + darmoisSkitovichDifference h g := by
  funext x
  simp only [darmoisSkitovichDifference, Pi.add_apply]
  ring

theorem darmoisSkitovichDifference_comm {A : Type*} [AddCommSemigroup A]
    (h k : A) (f : A → ℝ) :
    darmoisSkitovichDifference h (darmoisSkitovichDifference k f) =
      darmoisSkitovichDifference k (darmoisSkitovichDifference h f) := by
  funext x
  simp only [darmoisSkitovichDifference]
  rw [show x+h+k=x+k+h by ac_rfl]
  ring

theorem darmoisSkitovichDifference_finset_sum {ι A : Type*} [Add A]
    (h : A) (s : Finset ι) (f : ι → A → ℝ) :
    darmoisSkitovichDifference h (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, darmoisSkitovichDifference h (f i) x := by
  funext x
  simp only [darmoisSkitovichDifference, Finset.sum_sub_distrib]

theorem darmoisSkitovichDifference_linear_annihilation (a b r : ℝ) (f : ℝ → ℝ) :
    darmoisSkitovichDifference (r*b,-r*a)
      (fun z : ℝ × ℝ => f (a*z.1+b*z.2)) = 0 := by
  funext z
  dsimp [darmoisSkitovichDifference]
  rw [show a*(z.1+r*b)+b*(z.2+ -r*a) = a*z.1+b*z.2 by ring]
  simp

theorem darmoisSkitovichDifference_separated_annihilation
    (f g : ℝ → ℝ) (h k : ℝ) :
    darmoisSkitovichDifference (h,0)
      (darmoisSkitovichDifference (0,k) (fun z : ℝ × ℝ => f z.1 + g z.2)) = 0 := by
  funext z
  simp only [darmoisSkitovichDifference, Prod.fst_add, Prod.snd_add, add_zero]
  dsimp
  ring

theorem darmoisSkitovichDifference_eventually_zero {A : Type*}
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (f : A → ℝ) (hf : ∀ᶠ x in 𝓝 (0 : A), f x = 0) :
    ∀ᶠ z : A × A in 𝓝 (0,0), darmoisSkitovichDifference z.2 f z.1 = 0 := by
  have ha : Tendsto (fun z : A × A => z.1+z.2) (𝓝 (0,0)) (𝓝 0) := by
    have hc : Continuous (fun z : A × A => z.1+z.2) := by fun_prop
    simpa using hc.tendsto (0,0)
  have hx : Tendsto (Prod.fst : A × A → A) (𝓝 (0,0)) (𝓝 0) :=
    continuous_fst.tendsto (0,0)
  filter_upwards [ha.eventually hf, hx.eventually hf] with z h₁ h₂
  simp only [darmoisSkitovichDifference, h₁, h₂, sub_self]

end ProSto.Gaussian
