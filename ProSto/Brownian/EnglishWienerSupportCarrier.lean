import ProSto.Brownian.EnglishWienerGlobalHolder
import Mathlib.MeasureTheory.Measure.Support

/-! The English half-line Hölder support statement and the actual
full-measure compact-interval regularity carrier. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_wiener_support_and_compact_holder_carrier {d : ℕ} (hd : 0 < d) :
    let μ := sourceWienerMeasure d
    (∀ᵐ w ∂μ, w ∈ μ.support ∧
      (∀ S : Set ℝ≥0, S.OrdConnected → BddAbove S → (∃ a ∈ S, ∃ b ∈ S, a < b) →
        ∀ r : ℝ≥0, 0 < r →
          ((∃ C : ℝ≥0, HolderOnWith C r (fun t => WithLp.toLp 2 (w t)) S) ↔ r < 1/2)) ∧
      (∀ r C : ℝ≥0, ¬ HolderWith C r (fun t => WithLp.toLp 2 (w t)))) ∧
    ¬ (μ.support ⊆ {w | ∀ r : ℝ≥0, 0 < r → r < 1/2 →
        ∃ C : ℝ≥0, HolderWith C r (fun t => WithLp.toLp 2 (w t))}) := by
  have hs : ∀ᵐ w ∂sourceWienerMeasure d, w ∈ (sourceWienerMeasure d).support :=
    Measure.support_mem_ae
  obtain h := (hs.and (source_vector_wiener_sharp_holder d)).and (english_wiener_no_global_holder hd)
  constructor
  · filter_upwards [h] with w hw
    exact ⟨hw.1.1, fun S hS hb hn r hr => by simpa [Nat.ne_of_gt hd] using hw.1.2 S hS hb hn r hr, hw.2.2⟩
  · intro inc
    obtain ⟨w,hw⟩ := h.exists
    obtain ⟨C,hC⟩ := inc hw.1.1 (1/4) (by norm_num) (by norm_num)
    exact hw.2.2 (1/4) C hC

end ProSto.Brownian
