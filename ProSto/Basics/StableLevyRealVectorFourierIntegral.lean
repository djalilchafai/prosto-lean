import Mathlib.Probability.Independence.CharacteristicFunction

/-! The actual Euclidean joint characteristic function written as the
integral of the product of real-coordinate Fourier factors. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_real_vector_fourier_integral {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ι → Ω → ℝ) (hm : ∀ i, Measurable (Y i))
    (θ : EuclideanSpace ℝ ι) :
    charFun (P.map (fun ω => toLp 2 (fun i => Y i ω))) θ =
      ∫ ω, ∏ i, Complex.exp (((Y i ω*θ i : ℝ) : ℂ)*Complex.I) ∂P := by
  have hY : Measurable (fun ω => toLp 2 (fun i => Y i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp (measurable_pi_iff.mpr hm)
  rw [charFun_apply,integral_map hY.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  dsimp only
  have he : inner ℝ (toLp 2 (fun i => Y i ω)) θ = ∑ i, Y i ω*θ i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Real.inner_apply]
  rw [he,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

end ProSto.Basics
