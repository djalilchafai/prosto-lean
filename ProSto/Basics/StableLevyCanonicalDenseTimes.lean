import ProSto.Basics.StableLevyDenseTimeFilters

/-! A genuine canonical countable dense nonnegative time sequence starting
at zero, with actual strictly-right approximating coordinates at every
real time. No density or approximation contract is assumed of the model. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyDenseTimeSeed : ℕ → ℝ≥0 := Classical.choose (TopologicalSpace.exists_dense_seq ℝ≥0)

theorem stableLevyDenseTimeSeed_dense : DenseRange stableLevyDenseTimeSeed :=
  Classical.choose_spec (TopologicalSpace.exists_dense_seq ℝ≥0)

def stableLevyCanonicalDenseTimes : ℕ → ℝ≥0
  | 0 => 0
  | n+1 => stableLevyDenseTimeSeed n

theorem stableLevyCanonicalDenseTimes_zero : stableLevyCanonicalDenseTimes 0 = 0 := rfl

theorem stableLevyCanonicalDenseTimes_dense : DenseRange stableLevyCanonicalDenseTimes := by
  apply (stableLevyDenseTimeSeed_dense : Dense (Set.range stableLevyDenseTimeSeed)).mono
  rintro x ⟨n,rfl⟩
  exact ⟨n+1,rfl⟩

theorem stableLevy_dense_right_approx_exists (u : ℕ → ℝ≥0) (hu : DenseRange u)
    (t : ℝ≥0) (n : ℕ) :
    ∃ i, t < u i ∧ u i < t+((n+1 : ℕ) : ℝ≥0)⁻¹ := by
  have hp : 0 < ((n+1 : ℕ) : ℝ≥0)⁻¹ := by positivity
  obtain ⟨x,⟨i,rfl⟩,hi⟩ := (hu : Dense (Set.range u)).exists_between (lt_add_of_pos_right t hp)
  exact ⟨i,hi.1,hi.2⟩

def stableLevyDenseRightApprox (u : ℕ → ℝ≥0) (hu : DenseRange u) (t : ℝ≥0) (n : ℕ) : ℕ :=
  Classical.choose (stableLevy_dense_right_approx_exists u hu t n)

theorem stableLevyDenseRightApprox_bounds (u : ℕ → ℝ≥0) (hu : DenseRange u) (t : ℝ≥0) (n : ℕ) :
    t < u (stableLevyDenseRightApprox u hu t n) ∧
      u (stableLevyDenseRightApprox u hu t n) < t+((n+1 : ℕ) : ℝ≥0)⁻¹ :=
  Classical.choose_spec (stableLevy_dense_right_approx_exists u hu t n)

end ProSto.Basics
