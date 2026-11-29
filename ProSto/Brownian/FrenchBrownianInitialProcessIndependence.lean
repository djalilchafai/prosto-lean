import ProSto.Brownian.EnglishBrownianInitialGaussian
import Mathlib.Probability.Independence.Process.Basic

/-! The literal French finite-family initial independence extends to the
actual centered process with its product sigma algebra. Arbitrary index
families, repeated times and empty index domains are retained. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem IsFrenchSourceBrownian.initial_independent_centered_process
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) :
    IndepFun (B 0) (fun ω t => sourceCenteredProcess B t ω) P := by
  apply IndepFun.indepFun_process (hB.toIsEnglishSourceBrownian.measurable 0)
    hB.toIsEnglishSourceBrownian.center.measurable
  intro I
  let e := Fintype.equivFin I
  have hh := hB.initial_independent (Fintype.card I) (fun i => (e.symm i).val)
  have he := hh.comp measurable_id (Measurable.of_eval (fun i : I => measurable_pi_apply (e i)))
  simpa only [Function.comp_def,id_eq,Equiv.symm_apply_apply] using he

theorem IsFrenchSourceBrownian.initial_independent_centered_family
    {Ω S : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B) (u : S → ℝ≥0) :
    IndepFun (B 0) (fun ω i => sourceCenteredProcess B (u i) ω) P :=
  hB.initial_independent_centered_process.comp measurable_id
    (Measurable.of_eval (fun i => measurable_pi_apply (u i)))
end ProSto.Brownian
