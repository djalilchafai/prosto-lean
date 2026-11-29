import ProSto.Basics.StableLevyCountableGridUpcrossingMonotonicity
import ProSto.Basics.StableLevyCountableFourierUpcrossings

/-! Measurability and uniform expected crossing bounds for actual finite
countable-process grids. Horizon bounds are deterministic grid facts. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCountableGridFourier_measurable (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (I : Finset ℕ) :
    Measurable (stableLevyCountableGridFourier α p θ u hu0 I) :=
  (stableLevyFiniteGridFourierPath_measurable α p θ _).comp
    (measurable_pi_iff.mpr (fun j => measurable_pi_apply _))

theorem stableLevyCountableGridUpcrossings_measurable (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (I : Finset ℕ) (L : ℂ →L[ℝ] ℝ)
    (a b : ℝ) (hab : a < b) :
    Measurable (stableLevyCountableGridUpcrossings α p θ u hu0 I L a b) := by
  have hm (n : ℕ) : StronglyMeasurable (fun z : ℕ → ℝ =>
      L (stableLevyCountableGridFourier α p θ u hu0 I z n)) :=
    (L.measurable.comp ((measurable_pi_apply n).comp
      (stableLevyCountableGridFourier_measurable α p θ u hu0 I))).stronglyMeasurable
  exact (Filtration.stronglyAdapted_natural hm).measurable_upcrossingsBefore hab

theorem stableLevy_countable_grid_upcrossing_integral_bound (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (I : Finset ℕ) (T : ℝ≥0)
    (hT : stableLevyObservationSchedule I u (Fin.last (stableLevyObservationCount I u)) ≤ T)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, L z ≤ ‖z‖) (a b : ℝ) (hab : a < b) :
    (b-a)*(∫ z, (stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z : ℝ)
      ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))) ≤
      Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a| := by
  let s := stableLevyCountableObservationSelector u hu0 I
  have ht : u ∘ s = stableLevyObservationSchedule I u := by
    funext j
    exact stableLevyCountableObservationSelector_time u hu0 I j
  have hm : Monotone (u ∘ s) := ht.symm ▸ stableLevyObservationSchedule_mono I u
  have hz : u (s 0) = 0 := by
    change (u ∘ s) 0 = 0
    rw [ht,stableLevyObservationSchedule_zero]
  have hb := stableLevy_countable_fourier_upcrossing_bound α p θ hα hα2 hp0 hp1 u s hm hz
    L hL (stableLevyObservationCount I u+1) a b hab
  rw [ht] at hb
  have hfun (z : ℕ → ℝ) : stableLevyFourierUpcrossingFunctional a b L
      (stableLevyObservationCount I u+1)
      (stableLevyCountableGridFourier α p θ u hu0 I z) =
      (stableLevyCountableGridUpcrossings α p θ u hu0 I L a b z : ℝ) := by
    exact congrArg (fun n : ℕ => (n : ℝ))
      (stableLevy_upcrossings_pullback (fun n (w : ℕ → ℂ) => L (w n))
        (stableLevyCountableGridFourier α p θ u hu0 I) a b _ z).symm
  change (b-a)*(∫ z, stableLevyFourierUpcrossingFunctional a b L
    (stableLevyObservationCount I u+1) (stableLevyCountableGridFourier α p θ u hu0 I z)
    ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))) ≤ _ at hb
  simp_rw [hfun] at hb
  apply hb.trans
  gcongr

end ProSto.Basics
