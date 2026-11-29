import ProSto.Basics.StableLevyCountableRealOneSidedLimits

/-! A genuine measurable probability-one set of regular countable paths.
It is selected by measurable null supersets, without completing the raw
probability space or changing any filtration. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def StableLevyCountableRegular (u : ℕ → ℝ≥0) (z : ℕ → ℝ) : Prop :=
  ∀ t : ℝ≥0,
    (∃ c : ℝ, Tendsto z (stableLevyRightTimeFilter u t) (𝓝 c)) ∧
    (∃ c : ℝ, Tendsto z (stableLevyLeftTimeFilter u t) (𝓝 c))

theorem stableLevy_countable_regular_good_set_exists (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    ∃ G : Set (ℕ → ℝ), MeasurableSet G ∧
      (∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)), z ∈ G) ∧
      ∀ z ∈ G, StableLevyCountableRegular u z := by
  have hAE := stableLevy_countable_real_one_sided_limits_ae α p hα hα2 hp0 hp1 u hu0
  obtain ⟨N,hNsub,hNm,hNzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hAE)
  refine ⟨Nᶜ,hNm.compl,?_,?_⟩
  · rw [ae_iff]
    simpa only [Set.mem_compl_iff,not_not,Set.setOf_mem_eq] using hNzero
  · intro z hz
    by_contra hn
    exact hz (hNsub hn)

def stableLevyCountableRegularGoodSet (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) : Set (ℕ → ℝ) :=
  Classical.choose (stableLevy_countable_regular_good_set_exists α p hα hα2 hp0 hp1 u hu0)

theorem stableLevyCountableRegularGoodSet_spec (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    MeasurableSet (stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0) ∧
      (∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
        z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0) ∧
      ∀ z ∈ stableLevyCountableRegularGoodSet α p hα hα2 hp0 hp1 u hu0, StableLevyCountableRegular u z :=
  Classical.choose_spec (stableLevy_countable_regular_good_set_exists α p hα hα2 hp0 hp1 u hu0)

end ProSto.Basics
