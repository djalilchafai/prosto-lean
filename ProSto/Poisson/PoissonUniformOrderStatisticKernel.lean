import ProSto.Poisson.PoissonUniformOrderStatisticDensity
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.CondDistrib

/-! A genuine measurable Markov kernel for the printed conditional STU law.
Outside positive conditioning times its version is fixed to a Dirac mass. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonUniformSimplex_joint_measurable (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ poissonUniformSimplex n p.1} := by
  have he : {p : ℝ × (Fin n → ℝ) | p.2 ∈ poissonUniformSimplex n p.1} =
      {p | StrictMono p.2} ∩ ⋂ i : Fin n, {p | 0 < p.2 i ∧ p.2 i < p.1} := by
    ext p
    simp [poissonUniformSimplex]
  rw [he]
  exact ((poisson_strict_order_measurable n).preimage measurable_snd).inter
    (MeasurableSet.iInter fun i => by
      rw [Set.ofPred_and]
      exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst))

theorem poissonUniformOrderDensity_joint_measurable (n : ℕ) :
    Measurable (Function.uncurry (poissonUniformOrderDensity n)) := by
  classical
  change Measurable (fun p : ℝ × (Fin n → ℝ) =>
    if p.2 ∈ poissonUniformSimplex n p.1 then
      (n.factorial : ℝ≥0∞) * (ENNReal.ofReal p.1)⁻¹ ^ n else 0)
  exact (measurable_const.mul ((ENNReal.measurable_ofReal.comp measurable_fst).inv.pow_const n)).ite
    (poissonUniformSimplex_joint_measurable n) measurable_const

def poissonUniformOrderDensityKernel (n : ℕ) : Kernel ℝ (Fin n → ℝ) :=
  (Kernel.const ℝ (volume : Measure (Fin n → ℝ))).withDensity (poissonUniformOrderDensity n)

def poissonUniformOrderKernel (n : ℕ) : Kernel ℝ (Fin n → ℝ) :=
  Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ))) (poissonUniformOrderDensityKernel n)
    (Kernel.const ℝ (Measure.dirac (fun _ => 0)))

theorem poissonUniformOrderDensityKernel_apply (n : ℕ) (t : ℝ) :
    poissonUniformOrderDensityKernel n t = volume.withDensity (poissonUniformOrderDensity n t) := by
  rw [poissonUniformOrderDensityKernel,
    Kernel.withDensity_apply _ (poissonUniformOrderDensity_joint_measurable n), Kernel.const_apply]

theorem poissonUniformOrderKernel_apply_pos (n : ℕ) (t : ℝ) (ht : 0 < t) :
    poissonUniformOrderKernel n t = poissonUniformOrderStatisticLaw n t := by
  rw [poissonUniformOrderKernel, Kernel.piecewise_apply, ite_eq_left (show t ∈ Ioi (0 : ℝ) from ht),
    poissonUniformOrderDensityKernel_apply, poisson_uniform_order_statistic_density n t ht]

instance poissonUniformOrderKernel_markov (n : ℕ) : IsMarkovKernel (poissonUniformOrderKernel n) := by
  constructor
  intro t
  by_cases ht : 0 < t
  · rw [poissonUniformOrderKernel_apply_pos n t ht]
    let : Fact (0 < t) := ⟨ht⟩
    infer_instance
  · rw [poissonUniformOrderKernel, Kernel.piecewise_apply, ite_eq_right (show t ∉ Ioi (0 : ℝ) from ht), Kernel.const_apply]
    infer_instance

end ProSto.Poisson
