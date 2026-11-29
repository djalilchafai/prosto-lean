import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! Equality in the finite complex triangle inequality: all summands have
the same phase, expressed without a choice of argument or division by zero. -/
open Classical
noncomputable section
namespace ProSto.Markov
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem finiteComplex_triangle_phase (f : I → ℂ)
    (heq : ‖∑ j,f j‖=∑ j,‖f j‖) (i : I) :
    ‖∑ j,f j‖ • f i=‖f i‖ • (∑ j,f j) := by
  let R := ∑ j ∈ Finset.univ.erase i,f j
  have hsplit : (∑ j,f j)=f i+R := by
    dsimp [R]
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hnormsplit : (∑ j,‖f j‖)=‖f i‖+∑ j ∈ Finset.univ.erase i,‖f j‖ := by
    exact (Finset.add_sum_erase _ (fun j => ‖f j‖) (Finset.mem_univ i)).symm
  have hrest : ‖R‖≤∑ j ∈ Finset.univ.erase i,‖f j‖ := norm_sum_le _ _
  have htriangle : ‖f i+R‖≤‖f i‖+‖R‖ := norm_add_le _ _
  have he : ‖f i+R‖=‖f i‖+‖R‖ := by
    rw [hsplit,hnormsplit] at heq
    linarith
  have hp : ‖R‖ • f i=‖f i‖ • R := norm_add_eq_iff_real.mp he
  rw [hsplit,he,add_smul,smul_add,hp]

end ProSto.Markov
