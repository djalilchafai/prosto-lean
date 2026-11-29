import ProSto.Brownian.EnglishBrownianInitialIndependenceCounterexample
import Mathlib.Probability.Process.Adapted

/-! English396–401 asserts a natural-filtration converse under the weak
English bm definition116–133. The actual natural past contains the initial
value, and the anticipative source model violates increment/past independence.
This is stronger than merely observing its nonzero initial value. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def englishBrownianNaturalFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ :=
  Filtration.natural B (fun t => (hm t).stronglyMeasurable)

theorem englishBrownianNaturalFiltration_adapted
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable[englishBrownianNaturalFiltration B hm t] (B t) :=
  (Filtration.stronglyAdapted_natural (fun t => (hm t).stronglyMeasurable) t).measurable

theorem englishBrownianNaturalFiltration_initial_inclusion
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    MeasurableSpace.comap (B 0) inferInstance ≤ englishBrownianNaturalFiltration B hm t := by
  have h := measurable_iff_comap_le.mp (englishBrownianNaturalFiltration_adapted B hm 0)
  exact h.trans ((englishBrownianNaturalFiltration B hm).mono bot_le)

theorem englishBrownianAnticipative_initial_increment_not_independent (d : ℕ) (i : Fin d) :
    ¬ IndepFun (englishBrownianAnticipative d 0)
      (fun ω => englishBrownianAnticipative d 1 ω - englishBrownianAnticipative d 0 ω)
      (brownianSourceVectorProbability d) := by
  intro hi
  have hh := hi.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have he0 : (fun ω => englishBrownianAnticipative d 0 ω i) =ᵐ[brownianSourceVectorProbability d]
      (fun ω => -brownianSourceVectorModel d 1 ω i) := by
    filter_upwards [brownianSourceVectorModel_zero_ae d] with ω hω
    simp [englishBrownianAnticipative,hω]
  have he1 : (fun ω => (englishBrownianAnticipative d 1 ω-englishBrownianAnticipative d 0 ω) i)
      =ᵐ[brownianSourceVectorProbability d] (fun ω => brownianSourceVectorModel d 1 ω i) := by
    filter_upwards [brownianSourceVectorModel_zero_ae d] with ω hω
    simp [englishBrownianAnticipative,hω]
  have hind := hh.congr he0 he1
  have hm : MemLp (fun ω => brownianSourceVectorModel d 1 ω i) 2 (brownianSourceVectorProbability d) :=
    ((brownianSourceVectorModel_jointGaussian d).hasGaussianLaw_eval (i,1)).memLp_two
  have hc := hind.covariance_eq_zero hm.neg hm
  change covariance (-(fun ω => brownianSourceVectorModel d 1 ω i))
    (fun ω => brownianSourceVectorModel d 1 ω i) (brownianSourceVectorProbability d) = 0 at hc
  rw [covariance_neg_left] at hc
  have hv := brownianSourceVectorModel_covariance d i i 1 1
  simp only [ite_true,min_self,NNReal.coe_one] at hv
  linarith

theorem englishBrownianAnticipative_natural_past_increment_failure (d : ℕ) (i : Fin d) :
    ¬ Indep (MeasurableSpace.comap
      (fun ω => englishBrownianAnticipative d 1 ω-englishBrownianAnticipative d 0 ω) inferInstance)
      (englishBrownianNaturalFiltration (englishBrownianAnticipative d)
        (englishBrownianAnticipative_isEnglish d).measurable 0) (brownianSourceVectorProbability d) := by
  intro hi
  have hh := indep_of_indep_of_le_right hi (englishBrownianNaturalFiltration_initial_inclusion
    (englishBrownianAnticipative d) (englishBrownianAnticipative_isEnglish d).measurable 0)
  exact englishBrownianAnticipative_initial_increment_not_independent d i
    ((IndepFun_iff_Indep _ _ _).mpr hh.symm)

end ProSto.Brownian
