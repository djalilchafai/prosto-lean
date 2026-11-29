import ProSto.Martingales.PredictableTransformSourceLemma

/-! Coordinatewise predictable clipping repairs the source's AE boundedness
and positivity conventions (ch-martingales.tex61–65). Each clipping is a
continuous deterministic function of the original coordinate; no common
exceptional event is assumed measurable in F₀. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Martingales

def predictableTransformAEClip (C : ℝ) (H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => max (-C) (min C (H n ω))

def predictableTransformAEPositiveClip (C : ℝ) (H : ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  fun n ω => max 0 (min C (H n ω))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (H : ℕ → Ω → ℝ)

theorem predictableTransformAEClip_predictable (C : ℝ) (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (predictableTransformAEClip C H) := by
  apply IsStronglyPredictable.iff_measurable_add_one.mpr
  constructor
  · exact (measurable_const.max (measurable_const.min (hH.stronglyAdapted 0).measurable)).stronglyMeasurable
  · intro n
    exact (measurable_const.max (measurable_const.min (hH.measurable_add_one n).measurable)).stronglyMeasurable

theorem predictableTransformAEPositiveClip_predictable (C : ℝ) (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (predictableTransformAEPositiveClip C H) := by
  apply IsStronglyPredictable.iff_measurable_add_one.mpr
  constructor
  · exact (measurable_const.max (measurable_const.min (hH.stronglyAdapted 0).measurable)).stronglyMeasurable
  · intro n
    exact (measurable_const.max (measurable_const.min (hH.measurable_add_one n).measurable)).stronglyMeasurable

theorem predictableTransformAEClip_bound (C : ℝ) (hC : 0≤C) (n : ℕ) (ω : Ω) :
    ‖predictableTransformAEClip C H n ω‖≤C := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem predictableTransformAEPositiveClip_bound (C : ℝ) (hC : 0≤C) (n : ℕ) (ω : Ω) :
    0≤predictableTransformAEPositiveClip C H n ω ∧ ‖predictableTransformAEPositiveClip C H n ω‖≤C := by
  have hz : 0≤predictableTransformAEPositiveClip C H n ω := le_max_left _ _
  exact ⟨hz,by rw [Real.norm_of_nonneg hz];exact max_le hC (min_le_left _ _)⟩

theorem predictableTransformAEClip_ae (C : ℝ) (hB : ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C) (n : ℕ) :
    predictableTransformAEClip C H n =ᵐ[μ] H n := by
  filter_upwards [hB n] with ω hω
  rcases abs_le.mp hω with ⟨hl,hu⟩
  simp only [predictableTransformAEClip,min_eq_right hu,max_eq_right hl]

theorem predictableTransformAEPositiveClip_ae (C : ℝ) (hB : ∀ n,∀ᵐ ω ∂μ,|H n ω|≤C)
    (hp : ∀ n,0≤ᵐ[μ] H n) (n : ℕ) : predictableTransformAEPositiveClip C H n =ᵐ[μ] H n := by
  filter_upwards [hB n,hp n] with ω hω hz
  change 0≤H n ω at hz
  exact (show max 0 (min C (H n ω))=H n ω from by rw [min_eq_right (abs_le.mp hω).2,max_eq_right hz])

theorem discreteTransform_ae_congr_integrand (G : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ)
    (he : ∀ n,G n =ᵐ[μ] H n) (n : ℕ) : discreteTransform G X n =ᵐ[μ] discreteTransform H X n := by
  filter_upwards [ae_all_iff.mpr he] with ω hω
  exact Finset.sum_congr rfl (fun k hk => by rw [hω k])

end ProSto.Martingales
