import ProSto.Basics.StableDomainOfAttractionLongTail

/-! An actual positive-all-indices integer-quantile normalization, defined
from the original probability law. No normalizing sequence is supplied as
a hypothesis. The asymptotic tail identity is proved separately. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_integer_threshold_exists (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ stableDomainAbsoluteTail μ k < 1/((n : ℝ)+1) := by
  have hh := (stableDomainAbsoluteTail_tendsto_zero μ).comp tendsto_natCast_atTop_atTop
  have ht : 0 < 1/((n : ℝ)+1) := by positivity
  obtain ⟨k,hk,hbound⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hh.eventually (eventually_lt_nhds ht))).exists
  exact ⟨k,hk,hbound⟩

def stableDomainIntegerNormalizationIndex (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : ℕ :=
  Nat.find (stableDomain_integer_threshold_exists μ n)

def stableDomainIntegerNormalization (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) : ℝ :=
  stableDomainIntegerNormalizationIndex μ n

theorem stableDomainIntegerNormalization_spec (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    1 ≤ stableDomainIntegerNormalizationIndex μ n ∧
      stableDomainAbsoluteTail μ (stableDomainIntegerNormalization μ n) < 1/((n : ℝ)+1) :=
  Nat.find_spec (stableDomain_integer_threshold_exists μ n)

theorem stableDomainIntegerNormalization_positive (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    0 < stableDomainIntegerNormalization μ n := by
  unfold stableDomainIntegerNormalization
  exact_mod_cast (lt_of_lt_of_le (by omega : (0 : ℕ) < 1)
    (stableDomainIntegerNormalization_spec μ n).1)

theorem stableDomainIntegerNormalization_diverges (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    Tendsto (stableDomainIntegerNormalization μ) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [ht.eventually (eventually_lt_nhds (stableDomainAbsoluteTail_pos μ h R))]
    with n hn
  by_contra hx
  have hh := stableDomainAbsoluteTail_antitone μ (le_of_lt (lt_of_not_ge hx))
  have hs := (stableDomainIntegerNormalization_spec μ n).2
  linarith

theorem stableDomainIntegerNormalization_previous_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 2 ≤ stableDomainIntegerNormalizationIndex μ n) :
    1/((n : ℝ)+1) ≤ stableDomainAbsoluteTail μ (stableDomainIntegerNormalization μ n-1) := by
  let k := stableDomainIntegerNormalizationIndex μ n
  have hk : k-1 < k := by dsimp [k]; omega
  have hmin := Nat.find_min (stableDomain_integer_threshold_exists μ n) hk
  have hk1 : 1 ≤ k-1 := by dsimp [k]; omega
  have hh : ¬stableDomainAbsoluteTail μ ((k-1 : ℕ) : ℝ) < 1/((n : ℝ)+1) := by
    intro hlt
    exact hmin ⟨hk1,hlt⟩
  have he : ((k-1 : ℕ) : ℝ) = stableDomainIntegerNormalization μ n-1 := by
    rw [Nat.cast_sub (by dsimp [k]; omega),Nat.cast_one]
    rfl
  rw [he] at hh
  exact le_of_not_gt hh

end ProSto.Basics
