import Mathlib

/-!
# A constant distributional limit is a probability limit

Source: `ch-rappels.tex:600`. The Slutsky proof notes that convergence in law
to the constant `y` implies convergence in probability to `y`. The proof here
uses the bounded continuous cutoff which is zero at `y` and equals one once
the distance from `y` is at least `η`.
-/

open MeasureTheory Filter Topology

namespace ProSto.Basics

/-- Convergence against bounded continuous tests to the law concentrated at
`y` implies convergence in probability to `y`, by the source-style cutoff
function. -/
theorem convergenceInLaw_const_implies_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (y : ℝ) (hYmeas : ∀ n, Measurable (Y n))
    (hYLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (f y))) :
    ∀ η : ℝ, 0 < η →
      Tendsto (fun n => μ.real {ω | η ≤ |Y n ω - y|}) atTop (𝓝 0) := by
  intro η hη
  let cutoff : ℝ → ℝ := fun x => min 1 (dist x y / η)
  have hcutCont : Continuous cutoff := by
    apply Continuous.min continuous_const
    exact ((continuous_id.dist continuous_const).div_const η)
  have hcutNonneg (x : ℝ) : 0 ≤ cutoff x := by
    apply le_min
    · norm_num
    · exact div_nonneg dist_nonneg hη.le
  have hcutBound : ∀ x, |cutoff x| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (hcutNonneg x)]
    exact min_le_left _ _
  have hcutLaw := hYLaw cutoff hcutCont ⟨1, hcutBound⟩
  have hcutAtY : cutoff y = 0 := by simp [cutoff]
  have hcutTendsto : Tendsto (fun n => ∫ ω, cutoff (Y n ω) ∂μ)
      atTop (𝓝 0) := by
    simpa [hcutAtY] using hcutLaw
  have hAmeas (n : ℕ) : MeasurableSet {ω | η ≤ |Y n ω - y|} := by
    change MeasurableSet ((fun ω => |Y n ω - y|) ⁻¹' Set.Ici η)
    exact MeasurableSet.preimage measurableSet_Ici
      (measurable_abs.comp ((hYmeas n).sub measurable_const))
  have hCutInt (n : ℕ) : Integrable (fun ω => cutoff (Y n ω)) μ := by
    apply Integrable.of_bound ((hcutCont.measurable.comp (hYmeas n)).aestronglyMeasurable) 1
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hcutBound (Y n ω)
  have hIndicatorInt (n : ℕ) :
      Integrable (({ω | η ≤ |Y n ω - y|}).indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator (hAmeas n)
  have hEventLeIntegral (n : ℕ) :
      μ.real {ω | η ≤ |Y n ω - y|} ≤ ∫ ω, cutoff (Y n ω) ∂μ := by
    have hle :
        ({ω | η ≤ |Y n ω - y|}).indicator (fun _ : Ω => (1 : ℝ)) ≤ᵐ[μ]
          fun ω => cutoff (Y n ω) := by
      filter_upwards with ω
      change (if η ≤ |Y n ω - y| then (1 : ℝ) else 0) ≤ cutoff (Y n ω)
      by_cases hω : η ≤ |Y n ω - y|
      · have hdist : η ≤ dist (Y n ω) y := by simpa [Real.dist_eq] using hω
        have hratio : (1 : ℝ) ≤ dist (Y n ω) y / η :=
          (le_div_iff₀ hη).2 (by simpa using hdist)
        have hcut : cutoff (Y n ω) = 1 := by
          exact min_eq_left hratio
        simp [hω, hcut]
      · simp only [hω, ↓reduceIte]
        exact hcutNonneg (Y n ω)
    have hmono := integral_mono_ae (hIndicatorInt n) (hCutInt n) hle
    have hindicator :
        ∫ ω, ({ω | η ≤ |Y n ω - y|}).indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ =
          μ.real {ω | η ≤ |Y n ω - y|} := by
      rw [integral_indicator_const (1 : ℝ) (hAmeas n)]
      simp [Measure.real_def]
    rw [← hindicator]
    exact hmono
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hcutTendsto δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hqNonneg : 0 ≤ ∫ ω, cutoff (Y n ω) ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun ω =>
      hcutNonneg (Y n ω))
  have hlt := hN n hn
  have hqLt : ∫ ω, cutoff (Y n ω) ∂μ < δ := by
    simpa [Real.dist_eq, abs_of_nonneg hqNonneg] using hlt
  have hpNonneg : 0 ≤ μ.real {ω | η ≤ |Y n ω - y|} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_nonneg
  simpa [Real.dist_eq, abs_of_nonneg hpNonneg] using
    (hEventLeIntegral n).trans_lt hqLt

end ProSto.Basics
