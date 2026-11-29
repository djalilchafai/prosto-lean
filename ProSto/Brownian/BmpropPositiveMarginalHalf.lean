import Mathlib.Probability.BrownianMotion.Basic

/-!
# The positive half of a nondegenerate Brownian marginal

Source: `ch-brownien.tex`, proof of `bmprop` (ii), lines 659–668. The course
uses `P(B_t > 0) = 1/2`. This module isolates that one-time probability from the
centered Gaussian marginal supplied by `IsBrownianReal`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

theorem brownian_positive_marginal_half
    {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (brownian : IsBrownianReal B P) (t : ℝ≥0) (ht : t ≠ 0) :
    P {ω | 0 < B t ω} = ENNReal.ofReal (1 / 2 : ℝ) := by
  let μ : Measure ℝ := gaussianReal 0 t
  have hμprob : μ Set.univ = 1 := by
    simp [μ]
  have hμzero : μ ({0} : Set ℝ) = 0 := by
    exact (nullSingletonClass_gaussianReal ht).measure_singleton 0
  have hsym : μ (Set.Ioi (0 : ℝ)) = μ (Set.Iio 0) := by
    have hmap : μ.map (fun x : ℝ ↦ -x) = μ := by
      simp [μ, gaussianReal_map_neg]
    have heval := congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioi (0 : ℝ))) hmap
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi] at heval
    simpa [μ] using heval.symm
  have hpartition : Set.Ioi (0 : ℝ) ∪ (Set.Iio 0 ∪ {0}) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hx : x = 0
    · simp [hx]
    · rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
  have hdisj₁ : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio 0 ∪ {0}) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_singleton_iff] at hx₁ hx₂
    rcases hx₂ with hx₂ | hx₂ <;> linarith
  have hdisj₂ : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx₁ hx₂
    simp only [Set.mem_Iio, Set.mem_singleton_iff] at hx₁ hx₂
    linarith
  have hsum : μ (Set.Ioi (0 : ℝ)) + μ (Set.Iio 0) + μ ({0} : Set ℝ) = 1 := by
    have hinner : μ (Set.Iio (0 : ℝ) ∪ {0}) = μ (Set.Iio 0) + μ ({0} : Set ℝ) :=
      MeasureTheory.measure_union hdisj₂ (measurableSet_singleton 0)
    have houter : μ (Set.Ioi (0 : ℝ) ∪ (Set.Iio 0 ∪ {0})) =
        μ (Set.Ioi 0) + μ (Set.Iio 0 ∪ {0}) :=
      MeasureTheory.measure_union hdisj₁ (measurableSet_Iio.union (measurableSet_singleton 0))
    rw [← hpartition] at hμprob
    rw [houter, hinner] at hμprob
    simpa [add_assoc] using hμprob
  have hhalf : μ (Set.Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [hsym, hμzero] at hsum
    have hmul : 2 * μ (Set.Iio (0 : ℝ)) = 1 := by
      simpa [two_mul] using hsum
    have hfinite : μ (Set.Iio (0 : ℝ)) ≠ ⊤ := by
      have hle : μ (Set.Iio (0 : ℝ)) ≤ μ Set.univ :=
        measure_mono (Set.subset_univ (Set.Iio (0 : ℝ)))
      rw [hμprob] at hle
      exact ne_of_lt (lt_of_le_of_lt hle ENNReal.one_lt_top)
    have hreal := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at hreal
    have hrealhalf : (μ (Set.Iio (0 : ℝ))).toReal = 1 / 2 := by linarith
    rw [hsym]
    calc
      μ (Set.Iio (0 : ℝ)) = ENNReal.ofReal (μ (Set.Iio 0)).toReal :=
        (ENNReal.ofReal_toReal hfinite).symm
      _ = ENNReal.ofReal (1 / 2 : ℝ) := by rw [hrealhalf]
  rw [(brownian.toIsPreBrownianReal.hasLaw_eval t).measure_eq measurableSet_Ioi]
  simpa [μ, Set.Ioi] using hhalf

end ProSto.Brownian
