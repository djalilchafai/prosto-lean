import ProSto.Basics.IidRealLILSignedParts

/-! Recovering the original positive/negative restrictions from actual
magnitudes. These measure equalities retain all atoms and use only AE inverse
identities on the corresponding restrictions, without changing an underlying
raw filtration.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLILPositiveMagnitude_recover (ν : Measure ℝ) :
    (iidRealLILPositiveMagnitude ν).map (fun a : ℝ≥0 => (a : ℝ)) =
      ν.restrict (Ioi 0) := by
  rw [iidRealLILPositiveMagnitude, Measure.map_map (by fun_prop) (by fun_prop)]
  have he : ((fun a : ℝ≥0 => (a : ℝ)) ∘ Real.toNNReal) =ᵐ[ν.restrict (Ioi 0)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr he, Measure.map_id]

theorem iidRealLILNegativeMagnitude_recover (ν : Measure ℝ) :
    (iidRealLILNegativeMagnitude ν).map (fun a : ℝ≥0 => -(a : ℝ)) =
      ν.restrict (Iio 0) := by
  rw [iidRealLILNegativeMagnitude, Measure.map_map (by fun_prop) (by fun_prop)]
  have he : ((fun a : ℝ≥0 => -(a : ℝ)) ∘ (fun x : ℝ => (-x).toNNReal))
      =ᵐ[ν.restrict (Iio 0)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    change x < 0 at hx
    change -(((-x).toNNReal : ℝ)) = x
    rw [Real.coe_toNNReal (-x) (by linarith), neg_neg]
  rw [Measure.map_congr he, Measure.map_id]

theorem iidRealLIL_magnitude_decomposition (ν : Measure ℝ) :
    ν {0} • Measure.dirac 0 +
      (iidRealLILNegativeMagnitude ν).map (fun a : ℝ≥0 => -(a : ℝ)) +
      (iidRealLILPositiveMagnitude ν).map (fun a : ℝ≥0 => (a : ℝ)) = ν := by
  rw [iidRealLILNegativeMagnitude_recover, iidRealLILPositiveMagnitude_recover,
    ← Measure.restrict_singleton, add_assoc]
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hn hp
    change x < 0 at hn
    change 0 < x at hp
    linarith
  rw [← Measure.restrict_union hd measurableSet_Ioi]
  have hs : Iio (0 : ℝ) ∪ Ioi 0 = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_union, mem_Iio, mem_Ioi, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact ne_of_lt h
      · exact ne_of_gt h
    · intro h
      rcases lt_trichotomy x 0 with hn | hz | hp
      · exact Or.inl hn
      · exact (h hz).elim
      · exact Or.inr hp
  rw [hs, Measure.restrict_add_restrict_compl (measurableSet_singleton 0)]

end ProSto.Basics
