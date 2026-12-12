import ProSto.Markov.SourceMetropolisAcceptanceAndThinning
import ProSto.Markov.SourceBoltzmannGibbsLaw

/-! Gibbs acceptance for proposed moves, including the zero-support exception. -/
open MeasureTheory
noncomputable section
namespace ProSto.Markov

theorem symmetric_gibbs_acceptance {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty E] (V : E → ℝ)
    (finite : Summable (fun x => Real.exp (-V x))) (R : E → E → ℝ)
    (symm : ∀ x y, R x y = R y x) (x y : E) :
    let a := mhAcceptance ((gibbsMeasure V).real {x}) ((gibbsMeasure V).real {y}) (R x y) (R y x)
    a = (if 0 < R x y then min 1 (Real.exp (V x - V y)) else 0) ∧
    (0 < R x y → (V y ≤ V x → a = 1) ∧ (V x < V y → a = Real.exp (V x - V y))) := by
  intro a
  have ratio := (gibbs_energy_order_and_ratio V finite y x).2.2
  have eq : a = (if 0 < R x y then min 1 (Real.exp (V x - V y)) else 0) := by
    dsimp only [a,mhAcceptance]
    by_cases hp : 0 < R x y
    · rw [ite_eq_left hp,ite_eq_left hp, ← symm x y,mul_div_mul_right _ _ hp.ne',ratio]
    · simp [hp]
  refine ⟨eq,fun h => ?_⟩
  rw [eq,ite_eq_left h]
  exact ⟨fun le => min_eq_left (Real.one_le_exp (sub_nonneg.mpr le)),
    fun lt => min_eq_right (Real.exp_le_one_iff.mpr (sub_nonpos.mpr lt.le))⟩

/-- At an unavailable edge of the identity proposal, constant Gibbs energy
makes the unrestricted exponential formula one, while the printed rule gives zero. -/
theorem symmetric_gibbs_zero_proposal_counterexample :
    let V := fun _ : Fin 2 => (0 : ℝ)
    let R := fun x y : Fin 2 => if x = y then (1 : ℝ) else 0
    (∀ x y, R x y = R y x) ∧ (∀ x, ∑' y, R x y = 1) ∧
    mhAcceptance ((gibbsMeasure V).real {0}) ((gibbsMeasure V).real {1})
      (R 0 1) (R 1 0) = 0 ∧ min 1 (Real.exp (V 0 - V 1)) = 1 := by
  intro V R
  simp [R,V,eq_comm,mhAcceptance]

end ProSto.Markov
