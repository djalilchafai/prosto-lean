import ProSto.Martingales.MandelbrotCascadeLevelLaws
import ProSto.Poisson.InsurancePoissonRuinDriftExponentialVariance
import Mathlib.Probability.Independence.InfinitePi

/-! Explicit boundary resolutions for exam2025:151 and194.
The zeroth level is a singleton empty word, and the first-level energies
are independent in a genuine positive nonconstant mean-one iid model.
No dependence assertion for higher levels is refuted by these endpoints. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeWordLevel (k : ℕ) : Set (List Bool) := {v | v.length = k}

theorem mandelbrotCascadeWordLevel_zero : mandelbrotCascadeWordLevel 0 = {[]} := by
  ext v
  simp [mandelbrotCascadeWordLevel]

theorem mandelbrotCascadeWordLevel_zero_not_empty :
    mandelbrotCascadeWordLevel 0 ≠ ∅ := by
  rw [mandelbrotCascadeWordLevel_zero]
  exact Set.singleton_ne_empty []

namespace MandelbrotCascadeExponentialModel
open ProSto.Poisson

abbrev Ω := List Bool → ℝ
instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
def P : Measure Ω := Measure.infinitePi (fun _ : List Bool => expMeasure 1)
instance : IsProbabilityMeasure P := by unfold P; infer_instance
def W (v : List Bool) (ω : Ω) : ℝ := ω v

theorem weight_measurable (v : List Bool) : Measurable (W v) := measurable_pi_apply v

theorem weight_law (v : List Bool) : HasLaw (W v) (expMeasure 1) P :=
  (measurePreserving_eval_infinitePi (fun _ : List Bool => expMeasure 1) v).hasLaw

theorem weight_independent : iIndepFun W P :=
  iIndepFun_infinitePi (X := fun (_ : List Bool) (x : ℝ) => x) (fun _ => measurable_id)

theorem weight_identDistrib (v w : List Bool) : IdentDistrib (W v) (W w) P P :=
  (weight_law v).identDistrib (weight_law w)

theorem weight_integrable (v : List Bool) : Integrable (W v) P :=
  ((weight_law v).memLp (insuranceRuinDrift_exp_memLp_two (by norm_num))).integrable (by norm_num)

theorem weight_mean (v : List Bool) : (∫ ω, W v ω ∂P) = 1 := by
  simpa using (weight_law v).integral_eq.trans
    (integral_id_expMeasure (by norm_num : (0:ℝ)<1))

theorem weight_second_moment (v : List Bool) : (∫ ω, (W v ω)^2 ∂P) = 2 := by
  simpa using ((weight_law v).integral_comp
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x^2) (expMeasure 1))).trans
    (insuranceRuinDrift_exp_second_moment (by norm_num : (0:ℝ)<1))

theorem weight_positive (v : List Bool) : ∀ᵐ ω ∂P, 0 < W v ω := by
  apply ((weight_law v).ae_iff (by fun_prop)).mpr
  rw [ae_iff]
  rw [show {x : ℝ | ¬ 0 < x} = Iic 0 by ext x; simp]
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num : (0:ℝ)<1)]
  simp

theorem weight_nonconstant (v : List Bool) (r : ℝ) : ¬ (W v =ᵐ[P] fun _ => r) := by
  intro he
  have hm := integral_congr_ae he
  simp only [integral_const,probReal_univ,one_smul] at hm
  rw [weight_mean] at hm
  have hs : (∫ ω, (W v ω)^2 ∂P) = r^2 := by
    calc
      _ = ∫ _ : Ω, r^2 ∂P := integral_congr_ae (he.mono fun _ h => congrArg (fun x : ℝ => x^2) h)
      _ = r^2 := by simp
  rw [weight_second_moment,← hm] at hs
  norm_num at hs

/-- A genuine original model refutes the universal reading of the parenthesis
that same-level energies are never independent, since depth one is independent. -/
theorem literal_all_levels_dependent_false :
    ¬ (∀ k : ℕ, ¬ iIndepFun (fun a : mandelbrotCascadeLevel k =>
      mandelbrotCascadeVertexEnergy W 1 a) P) := by
  intro h
  exact h 1 (mandelbrotCascade_first_level_independent P W weight_independent 1)

theorem first_level_independent :
    iIndepFun (fun a : mandelbrotCascadeLevel 1 => mandelbrotCascadeVertexEnergy W 1 a) P :=
  mandelbrotCascade_first_level_independent P W weight_independent 1

end MandelbrotCascadeExponentialModel
end ProSto.Martingales
