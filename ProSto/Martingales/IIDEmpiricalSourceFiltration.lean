import ProSto.Martingales.ReverseMartingaleSourceFiniteHorizon
import ProSto.Martingales.IIDEmpiricalSourceEnlargement
import ProSto.Martingales.IIDEmpiricalSourceExchangeability

/-! Actual empirical sums, means and decreasing source sigma-algebras.
Index n here is the source index n+1. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ProSto.Martingales
noncomputable section

noncomputable def iidSourceBlockSum {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : Ω→ℝ :=
  fun ω=>∑ k∈Finset.range (n+1), Z k ω
noncomputable def iidSourceMean {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : Ω→ℝ :=
  fun ω=>iidSourceBlockSum Z n ω / (n+1 : ℕ)
@[instance_reducible] def iidSourcePastSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k∈Set.Iio (n+1), MeasurableSpace.comap (Z k) inferInstance
@[instance_reducible] def iidSourceFutureSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ k∈Set.Ici (n+1), MeasurableSpace.comap (Z k) inferInstance
@[instance_reducible] def iidSourceEmpiricalSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance ⊔ iidSourceFutureSigma Z n

theorem iidSourceBlockSum_succ {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) :
    iidSourceBlockSum Z (n+1) = iidSourceBlockSum Z n + Z (n+1) := by
  funext ω
  simp [iidSourceBlockSum, Finset.sum_range_succ]

theorem iidSourcePastSigma_coordinate {Ω : Type*} (Z : ℕ→Ω→ℝ) (n k : ℕ)
    (hk : k<n+1) : Measurable[iidSourcePastSigma Z n] (Z k) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)

theorem iidSourceFutureSigma_coordinate {Ω : Type*} (Z : ℕ→Ω→ℝ) (n k : ℕ)
    (hk : n+1≤k) : Measurable[iidSourceFutureSigma Z n] (Z k) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)

theorem iidSourceBlockSum_past_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) :
    Measurable[iidSourcePastSigma Z n] (iidSourceBlockSum Z n) := by
  exact Finset.measurable_sum _ (fun k hk=>iidSourcePastSigma_coordinate Z n k (Finset.mem_range.mp hk))

theorem iidSourceEmpiricalSigma_decreasing {Ω : Type*} (Z : ℕ→Ω→ℝ) :
    Antitone (iidSourceEmpiricalSigma Z) := by
  have hs (n : ℕ) : iidSourceEmpiricalSigma Z (n+1) ≤ iidSourceEmpiricalSigma Z n := by
    apply sup_le
    · apply Measurable.comap_le
      rw [iidSourceBlockSum_succ]
      apply Measurable.add
      · exact Measurable.of_comap_le le_sup_left
      · exact (iidSourceFutureSigma_coordinate Z n (n+1) le_rfl).mono le_sup_right le_rfl
    · apply iSup_le
      intro k
      apply iSup_le
      intro hk
      have hk' : k∈Set.Ici (n+1) := (Nat.le_succ (n+1)).trans hk
      exact (le_iSup_of_le k (le_iSup_of_le hk' le_rfl) :
        MeasurableSpace.comap (Z k) inferInstance ≤ iidSourceFutureSigma Z n).trans le_sup_right
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih => exact (hs j).trans ih

theorem iidSourceEmpiricalSigma_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Z : ℕ→Ω→ℝ) (hm : ∀ n, Measurable (Z n)) (n : ℕ) :
    iidSourceEmpiricalSigma Z n ≤ mΩ := by
  apply sup_le
  · exact (Finset.measurable_sum _ fun k _=>hm k).comap_le
  · exact iSup_le fun k=>iSup_le fun _=>(hm k).comap_le

theorem iidSourceMean_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) :
    Measurable[iidSourceEmpiricalSigma Z n] (iidSourceMean Z n) :=
  (Measurable.of_comap_le (show MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance ≤
    iidSourceEmpiricalSigma Z n from le_sup_left)).div_const _

theorem iidSourceMean_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : ℕ→Ω→ℝ) (hi : ∀ n, Integrable (Z n) μ) (n : ℕ) : Integrable (iidSourceMean Z n) μ :=
  (integrable_finsetSum (Finset.range (n+1)) (fun k _=>hi k)).div_const _

end
end ProSto.Martingales
