import ProSto.Brownian.WienerSourcePathSpace
import Mathlib.MeasureTheory.Group.Prod

/-! The triangular cumulative-sum coordinate change preserves actual
Lebesgue volume. This elementary shear is its induction step. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerCumulativeShear (d n : ℕ) :
    ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) ≃ᵐ ((Fin d → ℝ) × (Fin n → Fin d → ℝ)) where
  toFun z := (z.1,fun i => z.1+z.2 i)
  invFun z := (z.1,fun i => z.2 i-z.1)
  left_inv z := by ext i j <;> simp
  right_inv z := by ext i j <;> simp
  measurable_toFun := measurable_fst.prodMk (Measurable.of_eval (fun i => measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)))
  measurable_invFun := measurable_fst.prodMk (Measurable.of_eval (fun i => ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst))

theorem sourceWienerCumulativeShear_volume (d n : ℕ) :
    MeasurePreserving (sourceWienerCumulativeShear d n) := by
  have h := (MeasurePreserving.id (volume : Measure (Fin d → ℝ))).skew_product
    (show Measurable (fun z : (Fin d → ℝ) × (Fin n → Fin d → ℝ) => fun i => z.1+z.2 i) from
      Measurable.of_eval (fun i => measurable_fst.add ((measurable_pi_apply i).comp measurable_snd)))
    (Filter.Eventually.of_forall (fun x : Fin d → ℝ =>
      map_add_left_eq_self (volume : Measure (Fin n → Fin d → ℝ)) (fun _ => x)))
  exact h

end ProSto.Brownian
