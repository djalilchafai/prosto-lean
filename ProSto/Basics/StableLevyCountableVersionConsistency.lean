import ProSto.Basics.StableLevyOrderedDifferenceLaws

/-! A single actual probability-one event gives equal values at equal
countable times and zero values at time zero. No raw filtration equality
or global completeness is asserted. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_equal_times_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ i j, u i = u j → z i = z j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases hij : u i = u j
  · have hl := stableLevyCountableProcessLaw_sub α p hα hα2 hp0 hp1 u i j hij.le
    rw [hij,tsub_self,stableLevyProcessMarginal_zero] at hl
    filter_upwards [hl.ae_eq_of_dirac] with z hz
    exact fun _ => (sub_eq_zero.mp hz).symm
  · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)

theorem stableLevy_countable_zero_times_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ i, u i = 0 → z i = 0 := by
  apply ae_all_iff.mpr
  intro i
  by_cases hi : u i = 0
  · have hl := stableLevyCountableProcessLaw_eval α p hα hα2 hp0 hp1 u i
    rw [hi,stableLevyProcessMarginal_zero] at hl
    filter_upwards [hl.ae_eq_of_dirac] with z hz
    exact fun _ => hz
  · exact Filter.Eventually.of_forall (fun _ h => (hi h).elim)

end ProSto.Basics
