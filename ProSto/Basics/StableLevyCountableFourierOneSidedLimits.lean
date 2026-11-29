import ProSto.Basics.StableLevyLeftFourierLimits
import ProSto.Basics.StableLevyCountableAllRationalFourierCrossings

/-! One actual probability-one event gives finite complex left and right
Fourier limits at every nonnegative real time and every rational Fourier
parameter. The event is derived from the countable crossing estimates. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_fourier_one_sided_limits_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ (θ : ℚ) (t : ℝ≥0),
        (∃ c : ℂ, Tendsto (stableLevyCountableFourierObservation α p θ u z)
          (stableLevyRightTimeFilter u t) (𝓝 c)) ∧
        (∃ c : ℂ, Tendsto (stableLevyCountableFourierObservation α p θ u z)
          (stableLevyLeftTimeFilter u t) (𝓝 c)) := by
  filter_upwards [stableLevy_countable_all_rational_fourier_crossings_bounded α p hα hα2 hp0 hp1 u hu0]
    with z hz
  intro θ t
  obtain ⟨T,hT⟩ := exists_nat_gt ((t : ℝ)+1)
  have hBT : t+1 ≤ (T : ℝ≥0) := by exact_mod_cast hT.le
  have htT : t ≤ (T : ℝ≥0) := le_trans (le_add_of_nonneg_right (by positivity)) hBT
  have hcrossR : ∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ n,
      stableLevyCountableGridUpcrossings α p θ u hu0
        (stableLevyCountableCompactGrid u (T : ℝ≥0) n) Complex.reCLM a b z ≤ K :=
    fun a b hab => (hz θ T a b (Rat.cast_lt.mpr hab)).1
  have hcrossI : ∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ n,
      stableLevyCountableGridUpcrossings α p θ u hu0
        (stableLevyCountableCompactGrid u (T : ℝ≥0) n) Complex.imCLM a b z ≤ K :=
    fun a b hab => (hz θ T a b (Rat.cast_lt.mpr hab)).2
  constructor
  · obtain ⟨cr,hr⟩ := stableLevy_right_fourier_coordinate_limit α p θ u hu0 z (T : ℝ≥0) t (t+1)
      (lt_add_of_pos_right _ (by norm_num)) hBT Complex.reCLM Complex.re_le_norm hcrossR
    obtain ⟨ci,hi⟩ := stableLevy_right_fourier_coordinate_limit α p θ u hu0 z (T : ℝ≥0) t (t+1)
      (lt_add_of_pos_right _ (by norm_num)) hBT Complex.imCLM Complex.im_le_norm hcrossI
    have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
    refine ⟨(cr : ℂ)+(ci : ℂ)*Complex.I,?_⟩
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using hc
  · by_cases ht : t = 0
    · subst t
      refine ⟨0,?_⟩
      have he : Iio (0 : ℝ≥0) = ∅ := by ext x;simp
      simp only [stableLevyLeftTimeFilter,he,nhdsWithin_empty,Filter.comap_bot]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      obtain ⟨cr,hr⟩ := stableLevy_left_fourier_coordinate_limit α p θ u hu0 z (T : ℝ≥0) 0 t
        htpos htT Complex.reCLM Complex.re_le_norm hcrossR
      obtain ⟨ci,hi⟩ := stableLevy_left_fourier_coordinate_limit α p θ u hu0 z (T : ℝ≥0) 0 t
        htpos htT Complex.imCLM Complex.im_le_norm hcrossI
      have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
      refine ⟨(cr : ℂ)+(ci : ℂ)*Complex.I,?_⟩
      simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using hc

end ProSto.Basics
