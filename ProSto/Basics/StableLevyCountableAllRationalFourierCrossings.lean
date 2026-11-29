import ProSto.Basics.StableLevyCountableCompactCrossingsBounded

/-! A single actual probability-one event controls every rational Fourier
parameter, integer compact horizon, and rational crossing interval, for
both real and imaginary coordinates. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_all_rational_fourier_crossings_bounded (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ (θ : ℚ) (T : ℕ) (a b : ℚ), (a : ℝ) < (b : ℝ) →
        (∃ K : ℕ, ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
          (stableLevyCountableCompactGrid u (T : ℝ≥0) n) Complex.reCLM a b z ≤ K) ∧
        (∃ K : ℕ, ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
          (stableLevyCountableCompactGrid u (T : ℝ≥0) n) Complex.imCLM a b z ≤ K) := by
  apply ae_all_iff.mpr
  intro θ
  apply ae_all_iff.mpr
  intro T
  apply ae_all_iff.mpr
  intro a
  apply ae_all_iff.mpr
  intro b
  by_cases hab : (a : ℝ) < (b : ℝ)
  · filter_upwards [stableLevy_countable_fourier_compact_crossings_bounded α p θ hα hα2 hp0 hp1
        u hu0 (T : ℝ≥0) Complex.reCLM Complex.re_le_norm a b hab,
      stableLevy_countable_fourier_compact_crossings_bounded α p θ hα hα2 hp0 hp1
        u hu0 (T : ℝ≥0) Complex.imCLM Complex.im_le_norm a b hab] with z hr hi
    exact fun _ => ⟨hr,hi⟩
  · exact Filter.Eventually.of_forall (fun _ h => (hab h).elim)

end ProSto.Basics
