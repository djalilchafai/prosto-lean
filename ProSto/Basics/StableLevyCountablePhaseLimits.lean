import ProSto.Basics.StableLevyCountableFourierOneSidedLimits

/-! The original uncentered Fourier phases have actual one-sided limits;
the deterministic continuous exponential compensation is removed using
the proved time-filter convergence. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCountablePhase (θ : ℝ) (u : ℕ → ℝ≥0) (z : ℕ → ℝ) (i : ℕ) : ℂ :=
  Complex.exp (((θ*z (stableLevyCountableCoordinateRepresentative u i) : ℝ) : ℂ)*Complex.I)

theorem stableLevy_phase_limit_of_fourier (α p θ : ℝ) (u : ℕ → ℝ≥0) (z : ℕ → ℝ)
    (F : Filter ℕ) (t : ℝ≥0) (ht : Tendsto u F (𝓝 t)) (c : ℂ)
    (hc : Tendsto (stableLevyCountableFourierObservation α p θ u z) F (𝓝 c)) :
    Tendsto (stableLevyCountablePhase θ u z) F
      (𝓝 (Complex.exp (((t : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*c)) := by
  have htime := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (NNReal.continuous_coe.continuousAt.tendsto.comp ht)
  have he := Complex.continuous_exp.continuousAt.tendsto.comp
    (htime.mul_const (stableLevyContinuousCharacteristicExponent α p θ))
  apply (he.mul hc).congr'
  filter_upwards [] with i
  change Complex.exp (((u i : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ)*
      stableLevyCountableFourierObservation α p θ u z i = stableLevyCountablePhase θ u z i
  unfold stableLevyCountableFourierObservation stableLevyCountablePhase
  rw [← mul_assoc,← Complex.exp_add]
  have hz : ((u i : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ+
      -((u i : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p θ = 0 := by ring
  rw [hz,Complex.exp_zero,one_mul]

theorem stableLevy_countable_phase_one_sided_limits_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ (θ : ℚ) (t : ℝ≥0),
        (∃ c : ℂ, Tendsto (stableLevyCountablePhase θ u z) (stableLevyRightTimeFilter u t) (𝓝 c)) ∧
        (∃ c : ℂ, Tendsto (stableLevyCountablePhase θ u z) (stableLevyLeftTimeFilter u t) (𝓝 c)) := by
  filter_upwards [stableLevy_countable_fourier_one_sided_limits_ae α p hα hα2 hp0 hp1 u hu0] with z hz
  intro θ t
  obtain ⟨⟨cr,hr⟩,⟨cl,hl⟩⟩ := hz θ t
  constructor
  · exact ⟨_,stableLevy_phase_limit_of_fourier α p θ u z _ t
      ((tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).mono_right nhdsWithin_le_nhds) cr hr⟩
  · exact ⟨_,stableLevy_phase_limit_of_fourier α p θ u z _ t
      ((tendsto_comap : Tendsto u (stableLevyLeftTimeFilter u t) (𝓝[Iio t] t)).mono_right nhdsWithin_le_nhds) cl hl⟩

end ProSto.Basics
