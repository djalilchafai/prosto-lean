import ProSto.Basics.IidRealLILSizeBias
import ProSto.Basics.IidRealLILTwoPointLaw

/-! The actual randomized interval measure, written as two products with
size-biased factors. This form avoids requiring endpoint moments above two.
The zero atom is retained as the degenerate interval `(0,0)`.
Only interval-mixture construction is proved here, not a Brownian embedding.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILIntervalMixture (ν : Measure ℝ) (m : ℝ≥0) : Measure (ℝ≥0 × ℝ≥0) :=
  ν {0} • Measure.dirac (0, 0) +
    (iidRealLILNegativeMagnitude ν).prod
      (iidRealLILSizeBias (iidRealLILPositiveMagnitude ν) m) +
    (iidRealLILSizeBias (iidRealLILNegativeMagnitude ν) m).prod
      (iidRealLILPositiveMagnitude ν)

theorem iidRealLILIntervalMixture_density (ν : Measure ℝ) [IsFiniteMeasure ν]
    (m : ℝ≥0) :
    iidRealLILIntervalMixture ν m = ν {0} • Measure.dirac (0, 0) +
      ((iidRealLILNegativeMagnitude ν).prod (iidRealLILPositiveMagnitude ν)).withDensity
        (fun z => (((z.1 + z.2) / m : ℝ≥0) : ℝ≥0∞)) := by
  unfold iidRealLILIntervalMixture iidRealLILSizeBias
  rw [prod_withDensity_right (by fun_prop), prod_withDensity_left (by fun_prop), add_assoc,
    ← withDensity_add_left (by fun_prop) _]
  congr 2
  funext z
  simp only [Pi.add_apply]
  rw [← ENNReal.coe_add, ← add_div, add_comm z.2 z.1]

theorem iidRealLIL_magnitude_total_mass (ν : Measure ℝ) :
    ν {0} + iidRealLILNegativeMagnitude ν univ +
      iidRealLILPositiveMagnitude ν univ = ν univ := by
  rw [iidRealLILPositiveMagnitude, iidRealLILNegativeMagnitude,
    Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hneg : Disjoint ({0} : Set ℝ) (Iio 0) := by
    rw [Set.disjoint_left]
    intro x hx hn
    simpa [Set.mem_singleton_iff.mp hx] using hn
  have hpos : Disjoint (({0} : Set ℝ) ∪ Iio 0) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hp
    rcases hx with hz | hn
    · simpa [Set.mem_singleton_iff.mp hz] using hp
    · change x < 0 at hn
      change 0 < x at hp
      linarith
  rw [← measure_union hneg measurableSet_Iio, ← measure_union hpos measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_union, mem_singleton_iff, mem_Iio, mem_Ioi, mem_univ, iff_true]
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

theorem iidRealLILIntervalMixture_probability (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m : ℝ≥0) (hm : 0 < m)
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hp : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) = (m : ℝ))
    (hn : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) = (m : ℝ)) :
    IsProbabilityMeasure (iidRealLILIntervalMixture ν m) := by
  letI := iidRealLILSizeBias_probability (iidRealLILPositiveMagnitude ν) m hm
    ((iidRealLILPositiveMagnitude_memLp ν hL2).integrable (by norm_num)) hp
  letI := iidRealLILSizeBias_probability (iidRealLILNegativeMagnitude ν) m hm
    ((iidRealLILNegativeMagnitude_memLp ν hL2).integrable (by norm_num)) hn
  constructor
  simp only [iidRealLILIntervalMixture, Measure.add_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← univ_prod_univ, Measure.prod_prod, Measure.prod_prod]
  simp only [measure_univ, mul_one, one_mul]
  simpa using iidRealLIL_magnitude_total_mass ν

theorem iidRealLILIntervalMixture_clock_mean (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (m : ℝ≥0) (hm : 0 < m)
    (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hp : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) = (m : ℝ))
    (hn : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) = (m : ℝ)) :
    Integrable (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ) * z.2)
        (iidRealLILIntervalMixture ν m) ∧
      (∫ z : ℝ≥0 × ℝ≥0, (z.1 : ℝ) * z.2 ∂iidRealLILIntervalMixture ν m) =
        ∫ x : ℝ, x^2 ∂ν := by
  have hpl := iidRealLILPositiveMagnitude_memLp ν hL2
  have hnl := iidRealLILNegativeMagnitude_memLp ν hL2
  have hpi := hpl.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hni := hnl.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  letI := iidRealLILSizeBias_probability _ m hm hpi hp
  letI := iidRealLILSizeBias_probability _ m hm hni hn
  have hi0 : Integrable (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ) * z.2)
      (ν {0} • Measure.dirac (0, 0)) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hi1 := hni.mul_prod (iidRealLILSizeBias_integrable_id _ m hpl)
  have hi2 := (iidRealLILSizeBias_integrable_id _ m hnl).mul_prod hpi
  constructor
  · exact (hi0.add_measure hi1).add_measure hi2
  · rw [iidRealLILIntervalMixture, integral_add_measure (hi0.add_measure hi1) hi2,
      integral_add_measure hi0 hi1, integral_smul_measure, integral_dirac]
    simp only [NNReal.coe_zero, mul_zero, smul_zero, zero_add]
    rw [integral_prod_mul, integral_prod_mul, iidRealLILSizeBias_mean,
      iidRealLILSizeBias_mean, hp, hn]
    have hnz : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have he : (m : ℝ) *
          ((∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILPositiveMagnitude ν) / m) +
        ((∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILNegativeMagnitude ν) / m) * m =
          (∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILPositiveMagnitude ν) +
          (∫ a : ℝ≥0, (a : ℝ)^2 ∂iidRealLILNegativeMagnitude ν) := by
      field_simp
    rw [he]
    exact iidRealLIL_signed_second_moments ν hL2

def iidRealLILCommonMagnitudeMean (ν : Measure ℝ) : ℝ≥0 :=
  Real.toNNReal (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν)

theorem iidRealLILIntervalMixture_centered_construction (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hL2 : MemLp (id : ℝ → ℝ) 2 ν)
    (hc : (∫ x : ℝ, x ∂ν) = 0) (hv : 0 < Var[id; ν]) :
    0 < iidRealLILCommonMagnitudeMean ν ∧
      IsProbabilityMeasure (iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)) ∧
      Integrable (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ) * z.2)
        (iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)) ∧
      (∫ z : ℝ≥0 × ℝ≥0, (z.1 : ℝ) * z.2
        ∂iidRealLILIntervalMixture ν (iidRealLILCommonMagnitudeMean ν)) = Var[id; ν] := by
  have hp0 := iidRealLIL_positive_magnitude_mean_pos ν hL2 hc hv
  have hm : 0 < iidRealLILCommonMagnitudeMean ν := by
    simpa only [iidRealLILCommonMagnitudeMean, Real.toNNReal_pos] using hp0
  have hp : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILPositiveMagnitude ν) =
      (iidRealLILCommonMagnitudeMean ν : ℝ) := by
    exact (Real.coe_toNNReal _ hp0.le).symm
  have hn : (∫ a : ℝ≥0, (a : ℝ) ∂iidRealLILNegativeMagnitude ν) =
      (iidRealLILCommonMagnitudeMean ν : ℝ) := by
    rw [← iidRealLIL_signed_means_equal ν (hL2.integrable (by norm_num)) hc]
    exact hp
  refine ⟨hm, iidRealLILIntervalMixture_probability ν _ hm hL2 hp hn, ?_⟩
  have hh := iidRealLILIntervalMixture_clock_mean ν _ hm hL2 hp hn
  refine ⟨hh.1, ?_⟩
  rw [hh.2, variance_of_integral_eq_zero hL2.aemeasurable hc]
  rfl

end ProSto.Basics
