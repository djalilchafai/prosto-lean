import ProSto.Markov.TransitionEstimatorMLEKernelGeometry
import ProSto.Markov.CountableKernelLawAction

/-! Entrywise convex mixing and matrix products of countable transition
kernels in `ch-markov.tex`, lines 399–404. -/

namespace ProSto.Markov

variable {E : Type*} {P Q : E → E → ℝ}

/-- The source's two nonnegative coefficients give a stochastic kernel with
the specified entries, allowing either coefficient to vanish. -/
theorem source_kernel_mixture_stochastic
    (hP : P ∈ transitionMLERealKernels E) (hQ : Q ∈ transitionMLERealKernels E)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (fun x y => a * P x y + b * Q x y) ∈ transitionMLERealKernels E :=
  transitionMLERealKernels_convex E hP hQ ha hb hab

/-- Every entry of the product is the convergent sum over the intermediate
state, and each nonnegative row of the product still has total mass one. -/
theorem source_kernel_composition_stochastic
    (hP : P ∈ transitionMLERealKernels E) (hQ : Q ∈ transitionMLERealKernels E) :
    (∀ x y, HasSum (fun z => P x z * Q z y) (realKernelComp P Q x y)) ∧
    realKernelComp P Q ∈ transitionMLERealKernels E := by
  have row (x : E) := sourceKernelLawAction_probability Q (P x) hQ.1 hQ.2 (hP.2 x) (hP.1 x)
  refine ⟨?_, fun x => (row x).2, fun x => (row x).1⟩
  intro x y
  have joint := sourceKernelLawAction_joint_summable Q (P x) hQ.1 hQ.2 (hP.2 x) (hP.1 x)
  have hfiber := ((summable_prod_of_nonneg
    (fun p : E × E => mul_nonneg (hP.1 x p.2) (hQ.1 p.2 p.1))).mp joint.prod_symm).1 y
  exact hfiber.hasSum

end ProSto.Markov
