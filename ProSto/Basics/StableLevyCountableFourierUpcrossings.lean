import ProSto.Basics.StableLevyFiniteGridFourierPathLaw
import ProSto.Basics.StableLevyFiniteGridFourierUpcrossings
import ProSto.Basics.StableLevyCountableFiniteLaws
import ProSto.Basics.StableLevyUpcrossingNaturality

/-! Actual finite-grid upcrossing estimates on the constructed countable
time process. They are transported through proved finite-dimensional laws,
not assumed for the process as a regularity contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFourierUpcrossingFunctional (a b : ℝ) (L : ℂ →L[ℝ] ℝ) (N : ℕ)
    (z : ℕ → ℂ) : ℝ := (upcrossingsBefore a b (fun n (z : ℕ → ℂ) => L (z n)) N z : ℝ)

theorem stableLevyFourierUpcrossingFunctional_measurable (a b : ℝ) (hab : a < b)
    (L : ℂ →L[ℝ] ℝ) (N : ℕ) : Measurable (stableLevyFourierUpcrossingFunctional a b L N) := by
  have hm (n : ℕ) : StronglyMeasurable (fun z : ℕ → ℂ => L (z n)) :=
    (L.continuous.comp (continuous_apply n)).stronglyMeasurable
  have ha := Filtration.stronglyAdapted_natural hm
  exact (measurable_from_top : Measurable (fun n : ℕ => (n : ℝ))).comp
    (ha.measurable_upcrossingsBefore (N := N) hab)

theorem stableLevy_countable_fourier_upcrossing_bound (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) {k : ℕ} (s : Fin (k+1) → ℕ)
    (hu : Monotone (u ∘ s)) (hu0 : u (s 0) = 0)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, L z ≤ ‖z‖) (N : ℕ) (a b : ℝ) (hab : a < b) :
    (b-a)*(∫ x, stableLevyFourierUpcrossingFunctional a b L N
      (stableLevyFiniteGridFourierPath α p θ (u ∘ s) (fun j => x (s j)))
      ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ))) ≤
      Real.exp (((u ∘ s) (Fin.last k) : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a| := by
  let v := u ∘ s
  let C := stableLevyIndependentIncrementSequenceLaw α p hα hα2 hp0 hp1 (stableLevyFiniteGridDuration v)
  let Q : Measure (ℕ → ℝ) := stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u
  let target := (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v).map (stableLevyFiniteGridFourierPath α p θ v)
  have hvalue : HasLaw (fun x : ℕ → ℝ => fun j => x (s j))
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v) Q :=
    ⟨(by fun_prop : Measurable (fun x : ℕ → ℝ => fun j => x (s j))).aemeasurable,
      stableLevyCountableProcessLaw_ordered_selection α p hα hα2 hp0 hp1 u s hu hu0⟩
  have hφ : HasLaw (stableLevyFiniteGridFourierPath α p θ v) target
      (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 v) :=
    ⟨(stableLevyFiniteGridFourierPath_measurable α p θ v).aemeasurable,rfl⟩
  have hsource := hφ.fun_comp hvalue
  have hcanonical := stableLevy_finite_grid_fourier_path_law α p θ hα hα2 hp0 hp1 v hu
  have hHm : AEStronglyMeasurable (stableLevyFourierUpcrossingFunctional a b L N) target :=
    (stableLevyFourierUpcrossingFunctional_measurable a b hab L N).aestronglyMeasurable
  have he := (hsource.integral_comp hHm).trans (hcanonical.integral_comp hHm).symm
  have hb := stableLevy_fourier_upcrossing_bound C (fun j (z : ℕ → ℝ) => z j)
    (fun j => measurable_pi_apply j)
    (stableLevyIndependentIncrementSequenceLaw_independent α p hα hα2 hp0 hp1 _)
    α p θ hα hα2 hp0 hp1 _
    (stableLevyIndependentIncrementSequenceLaw_eval α p hα hα2 hp0 hp1 _)
    L hL N (v (Fin.last k)) (stableLevyFiniteGridDuration_real_prefix_le v hu N) a b
  change (b-a)*(∫ x, stableLevyFourierUpcrossingFunctional a b L N
    (stableLevyFiniteGridFourierPath α p θ v (fun j => x (s j))) ∂Q) ≤ _
  rw [show (∫ x, stableLevyFourierUpcrossingFunctional a b L N
    (stableLevyFiniteGridFourierPath α p θ v (fun j => x (s j))) ∂Q) = _ from he]
  have hfun : (stableLevyFourierUpcrossingFunctional a b L N ∘
      (fun z : ℕ → ℝ => fun n => stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
        (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration v j)) n z)) =
      (fun z => (upcrossingsBefore a b (fun n z => L
        (stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
          (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration v j)) n z)) N z : ℝ)) := by
    funext z
    exact congrArg (fun n : ℕ => (n : ℝ))
      (stableLevy_upcrossings_pullback (fun n (z : ℕ → ℂ) => L (z n))
        (fun z : ℕ → ℝ => fun n => stableLevyIndependentProduct (fun j (z : ℕ → ℝ) => z j)
          (fun j => stableLevyFourierFactor α p θ (stableLevyFiniteGridDuration v j)) n z) a b N z).symm
  rw [hfun]
  exact hb

end ProSto.Basics
