import ProSto.Brownian.KolmogorovContinuousVersions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A single uniform jump has the critical second moment bound with epsilon
zero on the half-line and admits no almost surely continuous modification. -/
open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceKolmogorovJumpLaw : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
def sourceKolmogorovJump (t : ℝ≥0) : ℝ → ℝ := (Iic (t:ℝ)).indicator (fun _ => 1)

theorem source_kolmogorov_zero_excess_counterexample :
    let P := sourceKolmogorovJumpLaw
    let X := sourceKolmogorovJump
    IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
    (∀ s t : ℝ≥0, s ≤ t → Integrable (fun ω => (X t ω-X s ω)^2) P ∧
      (∫ ω, (X t ω-X s ω)^2 ∂P) ≤ (t:ℝ)-s) ∧
    (∀ Y : ℝ≥0 → ℝ → ℝ, (∀ t, Y t =ᵐ[P] X t) → ∀ᵐ ω ∂P, ¬ Continuous (fun t => Y t ω)) := by
  let P := sourceKolmogorovJumpLaw
  let X := sourceKolmogorovJump
  have hp : IsProbabilityMeasure P := ⟨by simp [P,sourceKolmogorovJumpLaw,Real.volume_Ioc]⟩
  let := hp
  refine ⟨hp, fun _ => measurable_const.indicator measurableSet_Iic, ?_, ?_⟩
  · intro s t hst
    have hst' : (s:ℝ) ≤ t := hst
    have he : (fun ω => (X t ω - X s ω)^2) = (Ioc (s:ℝ) t).indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases hs : ω ≤ (s:ℝ)
      · simp [X, sourceKolmogorovJump, Set.indicator, hs, hs.trans hst', not_lt.mpr hs]
      · by_cases ht : ω ≤ (t:ℝ) <;> simp [X,sourceKolmogorovJump, Set.indicator, hs, ht, lt_of_not_ge hs]
    change Integrable (fun ω => (X t ω-X s ω)^2) P ∧ (∫ ω, (X t ω-X s ω)^2 ∂P) ≤ _
    rw [he,integral_indicator_const _ measurableSet_Ioc, smul_eq_mul,mul_one]
    refine ⟨(integrable_const _).indicator measurableSet_Ioc, ?_⟩
    rw [← Real.volume_real_Ioc_of_le hst']
    exact ENNReal.toReal_mono (Real.volume_Ioc .. ▸ ENNReal.ofReal_ne_top) (Measure.restrict_le_self _)
  · intro Y hY
    obtain ⟨S,hS,hD⟩ := exists_countable_dense ℝ≥0
    let := hS.to_subtype
    have hA : ∀ᵐ ω ∂P, ∀ u : S, Y u ω = X u ω := ae_all_iff.mpr (fun t => hY t)
    have hI : ∀ᵐ ω ∂P, ω ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [hA,hI,hY 0,hY 1] with ω hA hI h₀ h₁
    intro hc
    have h₀' : Y 0 ω = 0 := by simpa [X,sourceKolmogorovJump,Set.indicator,not_le.mpr hI.1] using h₀
    have h₁' : Y 1 ω = 1 := by simpa [X,sourceKolmogorovJump,Set.indicator,hI.2] using h₁
    have hcl : IsClosed {t | Y t ω ∈ ({0,1} : Set ℝ)} :=
      ((Set.toFinite ({0,1} : Set ℝ)).isClosed).preimage hc
    have hS' : S ⊆ {t | Y t ω ∈ ({0,1}:Set ℝ)} := by
      intro t ht
      change Y t ω ∈ ({0,1}:Set ℝ)
      rw [hA ⟨t,ht⟩]
      by_cases h : ω ≤ (t:ℝ) <;> simp [X, sourceKolmogorovJump,Set.indicator,h]
    have hall := hcl.closure_subset_iff.mpr hS'
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ 1 by norm_num) hc.continuousOn
      (show (1/2:ℝ) ∈ Icc (Y 0 ω) (Y 1 ω) by rw [h₀', h₁']; constructor <;> norm_num)
    have hup := hall (hD u)
    change Y u ω ∈ ({0,1}: Set ℝ) at hup
    change Y u ω = 1/2 at hu
    rw [hu] at hup
    norm_num at hup

end ProSto.Brownian
