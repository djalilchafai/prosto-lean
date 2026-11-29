import ProSto.Brownian.ItoSourceBoundedStoppingEventMix

/-! Continuous martingales remain martingales under actual stopping.
All raw paths are continuous for raw adaptation; AE-continuous source
versions are handled separately by explicit null augmentation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_continuous_stopped_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hC : ∀ ω, Continuous (fun t => M t ω))
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime F τ) :
    Martingale (MeasureTheory.stoppedProcess M τ) F P := by
  classical
  let X := MeasureTheory.stoppedProcess M τ
  have hXA : StronglyAdapted F X :=
    (hM.stronglyAdapted.isStronglyProgressive_of_continuous hC).stronglyAdapted_stoppedProcess hτ
  have hI (t : ℝ≥0) : Integrable (X t) P := by
    have hh := continuousBoundedStopping_integral P F M hM (Eventually.of_forall hC)
      (fun ω => min (τ ω) (t : ℝ≥0∞)) (hτ.min_const t) t (fun ω => min_le_right _ _)
    have he : X t=(fun ω => M (min (τ ω) (t : ℝ≥0∞)).toNNReal ω) :=
      funext (fun ω => sourceIto_stoppedProcess_apply M τ t ω)
    rw [he]
    exact hh.1
  have hset (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[F s] A) :
      (∫ ω in A, X s ω ∂P)=(∫ ω in A, X t ω ∂P) := by
    let ρ := sourceItoStoppingEventMix τ A s t
    have hρ := sourceItoStoppingEventMix_isStoppingTime F τ hτ A hst hA
    obtain ⟨hρI,hρE⟩ := continuousBoundedStopping_integral P F M hM (Eventually.of_forall hC)
      ρ hρ t (sourceItoStoppingEventMix_bound τ A hst)
    obtain ⟨hsI,hsE⟩ := continuousBoundedStopping_integral P F M hM (Eventually.of_forall hC)
      (fun ω => min (τ ω) (s : ℝ≥0∞)) (hτ.min_const s) s (fun ω => min_le_right _ _)
    have hsE' : (∫ ω, X s ω ∂P)=∫ ω, M 0 ω ∂P := by
      simpa only [X,sourceIto_stoppedProcess_apply] using hsE
    have he : (fun ω => M (ρ ω).toNNReal ω)-X s=
        A.indicator (fun ω => X t ω-X s ω) := by
      funext ω
      by_cases hω : ω ∈ A
      · simp only [Pi.sub_apply,ρ,sourceItoStoppingEventMix,ite_eq_left hω,
          indicator_of_mem hω,X,sourceIto_stoppedProcess_apply]
      · simp only [Pi.sub_apply,ρ,sourceItoStoppingEventMix,ite_eq_right hω,
          indicator_of_notMem hω,X,sourceIto_stoppedProcess_apply,sub_self]
    have hzero : (∫ ω, A.indicator (fun ω => X t ω-X s ω) ω ∂P)=0 := by
      rw [← he]
      simp only [Pi.sub_apply]
      rw [integral_sub hρI (hI s),hρE,hsE',sub_self]
    rw [integral_indicator (F.le s A hA),integral_sub (hI t).integrableOn (hI s).integrableOn] at hzero
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨hXA,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hI t)
  · intro A hA hfinite
    exact (hI s).integrableOn
  · intro A hA hfinite
    exact hset s t hst A hA
  · exact (hXA s).aestronglyMeasurable

end
end ProSto.Brownian
