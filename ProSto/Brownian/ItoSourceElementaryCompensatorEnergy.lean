import ProSto.Brownian.ItoSourceElementaryCompensatedSquare
import ProSto.Brownian.ItoSourceElementaryCadlagConvention

/-! The elementary compensated-square process uses the actual pathwise
Lebesgue energy, including arbitrary deterministic observation times.
Endpoint conventions are reconciled for every raw coefficient path. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
attribute [local instance] Classical.propDecidable

lemma itoSource_time_cell_truncated_integral (s v t : ℝ≥0) (hsv : s ≤ v) (c : ℝ) :
    (∫ r in Ioc 0 (t : ℝ), if r ∈ Ioc (s : ℝ) (v : ℝ) then c else 0) =
      c*((min t v : ℝ≥0)-(min t s : ℝ≥0) : ℝ) := by
  have he : (fun r : ℝ => if r ∈ Ioc (s : ℝ) (v : ℝ) then c else 0) =
      (Ioc (s : ℝ) (v : ℝ)).indicator (fun _ => c) := by
    funext r
    by_cases hr : r ∈ Ioc (s : ℝ) (v : ℝ) <;> simp [hr]
  rw [he,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc,max_eq_left s.coe_nonneg]
  by_cases hts : t ≤ s
  · have hv : min (v : ℝ) (t : ℝ) ≤ (s : ℝ) := (min_le_right _ _).trans hts
    rw [Ioc_eq_empty_of_le hv]
    simp only [Measure.restrict_empty,integral_zero_measure,min_eq_left hts,
      min_eq_left (hts.trans hsv),sub_self,mul_zero]
  · have hst := (lt_of_not_ge hts).le
    have hmin : (s : ℝ) ≤ min (v : ℝ) (t : ℝ) := le_min hsv hst
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hmin]
    simp only [min_eq_right hst,NNReal.coe_min]
    rw [min_comm]
    ring

lemma itoSourceElementaryCadlagIntegrand_time_ae {Ω : Type*}
    (τ : ℕ → ℝ≥0) (U : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (fun r : ℝ => itoSourceElementaryCadlagIntegrand τ U n r ω) =ᵐ[volume]
      (fun r => itoSourceElementaryIntegrand τ U n r ω) := by
  have htime : ∀ᵐ r ∂(volume : Measure ℝ), ∀ i : ℕ, r ≠ (τ i : ℝ) :=
    ae_all_iff.mpr (fun i => (volume : Measure ℝ).ae_ne (τ i : ℝ))
  filter_upwards [htime] with r hr
  apply Finset.sum_congr rfl
  intro i hi
  have hm : r ∈ Ico (τ i : ℝ) (τ (i+1) : ℝ) ↔ r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) := by
    constructor
    · intro h
      exact ⟨lt_of_le_of_ne h.1 (hr i).symm,h.2.le⟩
    · intro h
      exact ⟨h.1.le,lt_of_le_of_ne h.2 (hr (i+1))⟩
  simp only [itoSourceElementaryCell,hm]

lemma sourceItoElementaryCompensator_eq_integral {Ω : Type*}
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (U : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    sourceItoElementaryCompensator τ U n t ω=
      ∫ r in Ioc 0 (t : ℝ), (itoSourceElementaryCadlagIntegrand τ U n r ω)^2 := by
  have hae := (itoSourceElementaryCadlagIntegrand_time_ae τ U n ω).mono
    (fun r hr => congrArg (fun x : ℝ => x^2) hr)
  rw [integral_congr_ae (ae_restrict_of_ae hae)]
  simp_rw [itoSourceElementaryIntegrand_square τ hτ U n]
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hi (i : ℕ) : Integrable
      (fun r : ℝ => if r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) then (U i ω)^2 else 0)
      ((volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))) :=
    by
    have hc : Integrable (fun _ : ℝ => (U i ω)^2)
        ((volume : Measure ℝ).restrict (Ioc 0 (t : ℝ))) := integrable_const _
    convert hc.indicator (measurableSet_Ioc : MeasurableSet (Ioc (τ i : ℝ) (τ (i+1) : ℝ))) using 1
    funext r
    by_cases hr : r ∈ Ioc (τ i : ℝ) (τ (i+1) : ℝ) <;> simp [hr]
  rw [integral_finsetSum (Finset.range n) (fun i _ => hi i)]
  unfold sourceItoElementaryCompensator
  apply Finset.sum_congr rfl
  intro i hi
  exact (itoSource_time_cell_truncated_integral (τ i) (τ (i+1)) t
    (hτ (Nat.le_succ i)) ((U i ω)^2)).symm

end
end ProSto.Brownian
