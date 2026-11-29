import ProSto.Brownian.SourceWienerFuturePastIndependence

/-! The original-space second moment and deterministic interval energy. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

theorem source_wiener_restricted_square (f : SourceWienerHilbert) (s t : ℝ≥0) :
    ‖sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f‖^2 = ∫ r in Ioc (s:ℝ) t, (f r)^2 := by
  let g := sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f
  change ‖g‖^2 = _
  rw [← real_inner_self_eq_norm_sq, sourceWienerHilbert_inner_integral]
  change (∫ r, g r*g r ∂sourceWienerTimeMeasure) = _
  rw [← sourceWienerTimeMeasure_restrict_Ioc s t, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have hs : ∀ᵐ x ∂sourceWienerTimeMeasure, x ≠ (s:ℝ) := ae_restrict_of_ae ((volume : Measure ℝ).ae_ne _)
  filter_upwards [sourceWienerRestrict_ae (Icc (s:ℝ) t) measurableSet_Icc f, hs] with x hx hxs
  change g x = _ at hx
  rw [hx]
  rcases lt_or_gt_of_ne hxs with h | h <;> by_cases ht : x ≤ (t:ℝ) <;>
    simp [Set.indicator, mem_Icc, mem_Ioc, h.le, h, not_le.mpr h, not_lt.mpr h.le, ht, pow_two]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_increment_energy (f : SourceWienerHilbert) {s t : ℝ≥0} (hst : s ≤ t) :
    let M := sourceWienerMartingale P B hB hm f
    (∫ ω, (M t ω - M s ω)^2 ∂P) = ∫ r in Ioc (s:ℝ) t, (f r)^2 := by
  let M := sourceWienerMartingale P B hB hm f
  let g := sourceWienerRestrict (Icc (s:ℝ) t) measurableSet_Icc f
  let J := sourceWienerVariable P B hB g
  have he := (source_wiener_future_decomposition P B hB hm f hst).2.1
  have hsub : (fun ω => M t ω - M s ω) =ᵐ[P] J := by
    filter_upwards [he] with ω hω
    change M t ω = M s ω + J ω at hω
    linarith
  calc
    _ = ∫ ω, J ω * J ω ∂P := integral_congr_ae (hsub.mono (fun ω h => by change (M t ω - M s ω)^2 = J ω*J ω; rw [← pow_two]; exact congrArg (fun z => z^2) h))
    _ = inner ℝ g g := sourceWienerIntegral_product_integral P B hB g g
    _ = _ := (real_inner_self_eq_norm_sq g).trans (source_wiener_restricted_square f s t)

theorem source_wiener_bounded_increment_estimate (f : SourceWienerHilbert) {s t : ℝ≥0} (hst : s ≤ t)
    (K : ℝ≥0) (hK : ∀ᵐ r ∂sourceWienerTimeMeasure, ‖f r‖ ≤ K) :
    let M := sourceWienerMartingale P B hB hm f
    (∫ ω, (M t ω - M s ω)^2 ∂P) ≤ (K:ℝ)^2 * ((t:ℝ)-s) := by
  dsimp only
  rw [source_wiener_increment_energy P B hB hm f hst]
  have hR := sourceWienerTimeMeasure_restrict_Ioc s t
  have hf : IntegrableOn (fun r => (f r)^2) (Ioc (s:ℝ) t) := by
    rw [IntegrableOn, ← hR]
    exact ((memLp_two_iff_integrable_sq (Lp.stronglyMeasurable f).aestronglyMeasurable).mp (Lp.memLp f)).restrict
  have hbound : ∀ᵐ r ∂volume.restrict (Ioc (s:ℝ) t), (f r)^2 ≤ (K:ℝ)^2 := by
    rw [← hR]
    filter_upwards [ae_restrict_of_ae hK] with r hr
    exact (sq_le_sq).mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg] using hr)
  calc
    _ ≤ ∫ _ in Ioc (s:ℝ) t, (K:ℝ)^2 := integral_mono_ae hf (integrableOn_const (Real.volume_Ioc .. ▸ ENNReal.ofReal_ne_top)) hbound
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (show (s:ℝ) ≤ t from hst), mul_comm]

end ProSto.Brownian
