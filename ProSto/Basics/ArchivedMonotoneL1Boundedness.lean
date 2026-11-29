import ProSto.Basics.SourceIntegralLimitTheorems
import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! The archived comments accompanying monotone and dominated convergence,
`ch-rappels.tex`, lines 240–241 and 260–261. -/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Basics

/-- An increasing sequence of extended nonnegative observations has uniformly
bounded first moments exactly when its extended pointwise supremum is represented
almost surely by an integrable real limit and its real versions converge in L¹.
-/
theorem archived_monotone_L1_iff_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, AEMeasurable (F n) P)
    (hmono : ∀ᵐ ω ∂P, Monotone fun n => F n ω) :
    let S := fun ω => ⨆ n, F n ω
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, (∫⁻ ω, F n ω ∂P) ≤ C) ↔
      ∃ g : Ω → ℝ, Integrable g P ∧ (fun ω => ENNReal.ofReal (g ω)) =ᵐ[P] S ∧
        (∀ n, Integrable (fun ω => (F n ω).toReal) P) ∧
        Tendsto (fun n => lpNorm (fun ω => (F n ω).toReal-g ω) 1 P) atTop (𝓝 0) := by
  intro S
  have hs : AEMeasurable S P := AEMeasurable.iSup hm
  have hle (n : ℕ) (ω : Ω) : F n ω ≤ S ω := le_iSup (fun m => F m ω) n
  constructor
  · rintro ⟨C,hC,hb⟩
    have hfin : (∫⁻ ω, S ω ∂P) < ∞ := by
      exact (rappels_monotone_convergence P F hm hmono).le.trans_lt ((iSup_le hb).trans_lt hC)
    have he : ∀ᵐ ω ∂P, S ω < ∞ := ae_lt_top' hs hfin.ne
    let g := fun ω => (S ω).toReal
    have hg : Integrable g P := integrable_toReal_of_lintegral_ne_top hs hfin.ne
    have hreal : (fun ω => ENNReal.ofReal (g ω)) =ᵐ[P] S :=
      he.mono fun ω hω => ENNReal.ofReal_toReal hω.ne
    have hdom (n : ℕ) : ∀ᵐ ω ∂P, ‖(F n ω).toReal‖ ≤ g ω := by
      filter_upwards [he] with ω hω
      simpa [g, Real.norm_of_nonneg ENNReal.toReal_nonneg] using ENNReal.toReal_mono hω.ne (hle n ω)
    have hl : ∀ᵐ ω ∂P, Tendsto (fun n => (F n ω).toReal) atTop (𝓝 (g ω)) := by
      filter_upwards [hmono,he] with ω hw hω
      exact (ENNReal.continuousAt_toReal hω.ne).tendsto.comp (tendsto_atTop_iSup hw)
    obtain ⟨hi,_,hL,_⟩ := source_dominated_L1_and_expectation_limit P
      (fun n ω => (F n ω).toReal) g g (fun n => (hm n).ennreal_toReal.aestronglyMeasurable) hg hdom hl
    exact ⟨g,hg,hreal,hi,hL⟩
  · rintro ⟨g,hg,he,_⟩
    have hfin : (∫⁻ ω, S ω ∂P) < ∞ := by
      rw [← lintegral_congr_ae he]
      apply lt_of_le_of_lt (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (le_abs_self (g ω)))
      simpa [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm _).mp hg.hasFiniteIntegral
    exact ⟨_,hfin,fun n => lintegral_mono (hle n)⟩

/-- Once the first moments are bounded, all original observations are finite
almost surely on a single event, and their extended first-mean error is exactly
the difference of the extended expectations. -/
theorem archived_monotone_first_mean_error {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ≥0∞) (hm : ∀ n, AEMeasurable (F n) P)
    {C : ℝ≥0∞} (hC : C < ∞) (hb : ∀ n, (∫⁻ ω, F n ω ∂P) ≤ C) :
    (∀ᵐ ω ∂P, ∀ n, ENNReal.ofReal (F n ω).toReal = F n ω) ∧
    ∀ n, (∫⁻ ω, (⨆ j, F j ω) - F n ω ∂P) =
      (∫⁻ ω, ⨆ j, F j ω ∂P) - (∫⁻ ω, F n ω ∂P) := by
  constructor
  · exact ae_all_iff.mpr fun n => (ae_lt_top' (hm n) ((hb n).trans_lt hC).ne).mono
      fun _ hω => ENNReal.ofReal_toReal hω.ne
  · exact fun n => lintegral_sub' (hm n) ((hb n).trans_lt hC).ne
      (ae_of_all P fun ω => le_iSup (fun j => F j ω) n)

/-- Domination by an integrable observation supplies uniform integrability on the
original finite measure space. The accompanying a.s. convergence then gives the
first-mean convergence from the surrounding active theorem. -/
theorem archived_dominated_family_UI {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (F : ℕ → Ω → ℝ) (D : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (F n) P) (hD : Integrable D P)
    (hb : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ D ω) :
    UniformIntegrable F 1 P ∧ ∀ f : Ω → ℝ,
      (∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (f ω))) →
      Integrable f P ∧ Tendsto (fun n => lpNorm (F n - f) 1 P) atTop (𝓝 0) := by
  have hui := ProSto.Martingales.source_uniformIntegrable_of_integrable_dominator P F hm D hD hb
  refine ⟨hui,?_⟩
  intro f hf
  have hL := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hm
    (hui.memLp_of_ae_tendsto hf) hui.1 hf
  refine ⟨hui.integrable_of_ae_tendsto hf,?_⟩
  simpa only [Function.comp_def,toReal_eLpNorm,ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hL

end ProSto.Basics
