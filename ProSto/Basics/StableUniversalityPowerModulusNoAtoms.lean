import ProSto.Basics.StableUniversalityFourierNoAtoms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Every nondegenerate stable characteristic modulus, including alpha=2,
vanishes at infinity and is atomless. The modulus condition is displayed
explicitly; it is a property of a proposed target law, never a convergence or
original-domain assumption. The later iid obstruction excludes ALL atomless
limits, and therefore this entire (even broader) characteristic target class. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_power_modulus_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {α c : ℝ} (hα : 0<α) (hc : 0<c)
    (hφ : ∀ t : ℝ, ‖charFun ν t‖=Real.exp (-c*|t|^α)) : NullSingletonClass ν := by
  apply stableUniversality_fourier_noAtoms ν
  · simp_rw [hφ]
    exact Real.tendsto_exp_atBot.comp
      (((tendsto_rpow_atTop hα).comp tendsto_abs_atTop_atTop).const_mul_atTop_of_neg (by linarith))
  · simp_rw [hφ]
    exact Real.tendsto_exp_atBot.comp
      (((tendsto_rpow_atTop hα).comp tendsto_abs_atBot_atTop).const_mul_atTop_of_neg (by linarith))

end ProSto.Basics
