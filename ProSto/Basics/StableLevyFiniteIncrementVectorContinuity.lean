import ProSto.Basics.StableLevyFiniteIncrementVectorCharacteristic

/-! Continuity of actual finite stable-increment characteristic functions
under convergence of every actual duration, including zero durations. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteIncrementLaw_characteristic_tendsto {ι : Type*} [Fintype ι]
    (α p : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (r : ℕ → ι → ℝ≥0) (s : ι → ℝ≥0) (hr : ∀ i, Tendsto (fun n => r n i) atTop (𝓝 (s i)))
    (θ : EuclideanSpace ℝ ι) :
    Tendsto (fun n => charFun ((stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 (r n)).map (toLp 2)) θ)
      atTop (𝓝 (charFun ((stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1 s).map (toLp 2)) θ)) := by
  simp_rw [stableLevyFiniteIncrementLaw_euclidean_characteristic]
  apply tendsto_finset_prod
  intro i hi
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (NNReal.continuous_coe.continuousAt.tendsto.comp (hr i))
  exact Complex.continuous_exp.continuousAt.tendsto.comp (hc.mul_const _)

end ProSto.Basics
