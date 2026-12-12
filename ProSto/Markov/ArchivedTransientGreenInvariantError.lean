import ProSto.Markov.SourceGreenGeneratorInverse
import ProSto.Markov.BiasedIntegerInvariantCone

/-! Archived proposal at French Markov lines 1889–1892.  Both proposed
equalities fail at every diagonal of a transient transition kernel. -/
open Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem archived_transient_green_correction (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (ht : CanonicalKernelTransient K hr) (x y : E) :
    let G := kernelGreenPotential K
    let δ : ℝ≥0∞ := if x=y then 1 else 0
    G y x = ∑' n, countableKernelPower K n y x ∧ G y x ≠ ⊤ ∧
    δ + countableKernelComp K G x y = G x y ∧
    δ + countableKernelComp G K x y = G x y ∧
    countableKernelComp K G x x ≠ 1 + G x x ∧ countableKernelComp G K x x ≠ G x x := by
  intro G δ
  have split (a b : E) : G a b = (if a=b then 1 else 0) + kernelGreenPotentialStar K a b := by
    exact tsum_eq_zero_add' CompleteLattice.summable
  have hfin : G x x ≠ ⊤ := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hr x (ht x) x
  have hstar : kernelGreenPotentialStar K x x ≠ ⊤ := (ENNReal.add_ne_top.mp ((split x x) ▸ hfin)).2
  have lt : kernelGreenPotentialStar K x x < G x x := by
    rw [split x x,ite_eq_left rfl]
    apply lt_of_le_of_ne (le_add_left le_rfl)
    intro he
    have hr := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add ENNReal.one_ne_top hstar, ENNReal.toReal_one] at hr
    linarith
  have prod := greenProductsStar K x y
  have diag := greenProductsStar K x x
  refine ⟨rfl,canonicalGreen_incoming_finite_of_returnProbability_lt_one K hr x (ht x) y,?_,?_,?_,?_⟩
  · exact (congrArg (δ + ·) prod.1).trans (split x y).symm
  · exact (congrArg (δ + ·) prod.2).trans (split x y).symm
  · exact (diag.1.trans_lt (lt.trans_le (le_add_left le_rfl))).ne
  · exact (diag.2.trans_lt lt).ne

theorem archived_green_integer_counterexample :
    let G := kernelGreenPotential biasedIntegerKernel
    CanonicalKernelTransient biasedIntegerKernel biasedIntegerKernel_row_sum ∧
    countableKernelComp biasedIntegerKernel G 0 0 ≠ 1 + G 0 0 ∧
    countableKernelComp G biasedIntegerKernel 0 0 ≠ G 0 0 := by
  have h := archived_transient_green_correction biasedIntegerKernel biasedIntegerKernel_row_sum
    biasedIntegerKernel_transient 0 0
  exact ⟨biasedIntegerKernel_transient,h.2.2.2.2⟩

end ProSto.Markov
