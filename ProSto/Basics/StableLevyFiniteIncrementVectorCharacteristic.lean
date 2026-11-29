import ProSto.Basics.StableLevyFiniteIncrementLaws
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The actual joint characteristic function of every independent stable
increment vector, including zero durations and zero-dimensional vectors. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteIncrementLaw_euclidean_characteristic {ι : Type*} [Fintype ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ι → ℝ≥0) (θ : EuclideanSpace ℝ ι) :
    charFun ((stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 r).map (toLp 2)) θ =
      ∏ i, Complex.exp (((r i : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p (θ i)) := by
  have he := (iIndepFun_iff_charFun_pi (fun i => (measurable_pi_apply i).aemeasurable)).mp
    (stableLevyFiniteIncrementLaw_independent α p hα hα2 hp0 hp1 r) θ
  simp only [(stableLevyFiniteIncrementLaw_eval α p hα hα2 hp0 hp1 r _).map_eq] at he
  simp_rw [stableLevyProcessMarginal_characteristic] at he
  exact he

end ProSto.Basics
