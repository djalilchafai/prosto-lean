import ProSto.Gaussian.RejectionSamplerReturnedVariable

/-! Compute the law of the actual first selected mark by disjoint first-hit
events. Only the actual row measure is used; no proposed returned law or
termination contract is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

theorem rejectionSampler_returned_measure_sum {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (hpos : μ A ≠ 0) (v : α → ℝ) (hv : Measurable v) (s : Set ℝ) (hs : MeasurableSet s) :
    rejectionSamplerIidLaw μ {ω | rejectionSamplerReturned A v ω∈s} =
      ∑' n : ℕ, (μ Aᶜ)^n*μ (A∩v ⁻¹' s) := by
  have he : {ω | rejectionSamplerReturned A v ω∈s} =ᵐ[rejectionSamplerIidLaw μ]
      ⋃ n, rejectionSamplerFirstMarked A (A∩v ⁻¹' s) n := by
    filter_upwards [rejectionSampler_termination_ae μ A hA hpos] with ω hω
    exact propext (rejectionSampler_returned_event_iff A v s ω hω)
  have hd : Pairwise (fun m n => Disjoint
      (rejectionSamplerFirstMarked A (A∩v ⁻¹' s) m)
      (rejectionSamplerFirstMarked A (A∩v ⁻¹' s) n)) := by
    intro m n hmn
    apply Set.disjoint_left.mpr
    intro ω hm hn
    rcases lt_or_gt_of_ne hmn with hh|hh
    · exact hn.2 m hh hm.1.1
    · exact hm.2 n hh hn.1.1
  rw [measure_congr he,measure_iUnion hd
    (rejectionSampler_firstMarked_measurable A _ hA (hA.inter (hs.preimage hv)))]
  apply tsum_congr
  intro n
  exact rejectionSampler_firstMarked_measure μ A _ hA (hA.inter (hs.preimage hv)) n

theorem rejectionSampler_index_geometric_hasLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α) (hA : MeasurableSet A)
    (hpos : μ A ≠ 0) :
    HasLaw (rejectionSamplerIndex A) (geometricMeasure (rejectionSamplerSuccessParameter μ A))
      (rejectionSamplerIidLaw μ) := by
  refine ⟨(rejectionSampler_index_measurable A hA).aemeasurable,?_⟩
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (rejectionSampler_index_measurable A hA) (measurableSet_singleton n)]
  have he : (rejectionSamplerIndex A) ⁻¹' {n} =ᵐ[rejectionSamplerIidLaw μ]
      rejectionSamplerFirstEvent A n := by
    filter_upwards [rejectionSampler_termination_ae μ A hA hpos] with ω ht
    apply propext
    change rejectionSamplerIndex A ω=n ↔ ω∈rejectionSamplerFirstEvent A n
    constructor
    · intro hi
      apply (rejectionSampler_firstTime_eq_iff A ω n).mp
      rw [rejectionSampler_firstTime_eq_index A ω ht,hi]
    · intro hn
      have hh := (rejectionSampler_firstTime_eq_iff A ω n).mpr hn
      have hc : (rejectionSamplerIndex A ω : WithTop ℕ)=(n : WithTop ℕ) :=
        (rejectionSampler_firstTime_eq_index A ω ht).symm.trans hh
      exact_mod_cast hc
  rw [measure_congr he]
  exact rejectionSampler_firstEvent_geometric μ A hA hpos n

end ProSto.Gaussian
