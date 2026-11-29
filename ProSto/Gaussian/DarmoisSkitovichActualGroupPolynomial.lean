import ProSto.Gaussian.DarmoisSkitovichGroupCharacteristic

/-! The actual grouped law has a locally polynomial characteristic logarithmic
modulus under only the source independent-coordinate and independent-form
premises. No probability characterization is assumed here. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_actual_group_log_polynomial {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) (r : DarmoisSkitovichRatioIndex a b) :
    ∃ d : ℕ, ∃ ε > 0, ∃ c : Fin (d+1) → ℝ, ∀ t : ℝ, |t| < ε →
      darmoisSkitovichLogModulus (P.map (darmoisSkitovichGroupVariable a b X r)) t =
        ∑ k, c k*t^(k:ℕ) := by
  obtain ⟨d,δ,hδ,c,hc⟩ := darmoisSkitovich_actual_group_profile_polynomial P X hm hi a b hab r
  have he := darmoisSkitovich_group_logModulus_eventually P X hm hi a b r
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d,min δ η,lt_min hδ hη,c,?_⟩
  intro t ht
  have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
  have htη : |t| < η := lt_of_lt_of_le ht (min_le_right _ _)
  exact (hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using htη)).trans (hc t htδ)

end ProSto.Gaussian
