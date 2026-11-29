import ProSto.Basics.StableLevyFourierMartingaleBounds
import Mathlib.Probability.Martingale.Upcrossing

/-! Uniform finite-grid Fourier upcrossing estimates derived from the
actual stable increment laws. These estimates do not assume càdlàg paths. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_fourier_upcrossing_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (α p θ : ℝ) (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (d : ℕ → ℝ≥0)
    (hl : ∀ n, HasLaw (X n) (stableLevyProcessMarginal α p hα hα2 hp0 hp1 (d n)) P)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ z, L z ≤ ‖z‖) (N : ℕ) (T : ℝ≥0)
    (hN : (∑ j : Fin N, (d j.val : ℝ)) ≤ T) (a b : ℝ) :
    (b-a)*(∫ ω, (upcrossingsBefore a b
      (fun n ω => L (stableLevyIndependentProduct X (fun j => stableLevyFourierFactor α p θ (d j)) n ω)) N ω : ℝ) ∂P) ≤
      Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)+|a| := by
  let M := stableLevyIndependentProduct X (fun j => stableLevyFourierFactor α p θ (d j))
  let F := ProSto.Martingales.simpleWalkIncrementFiltration X hm
  have hM : Martingale M F P := stableLevy_fourier_factor_martingale P X hm hi α p θ hα hα2 hp0 hp1 d hl
  have hR := stableLevy_complex_martingale_real_linear P F M hM L
  have hup := hR.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
  apply hup.trans
  let C := Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)
  have hbound (ω : Ω) : (L (M N ω)-a)⁺ ≤ C+|a| := by
    have hb := (hL (M N ω)).trans (stableLevy_fourier_product_horizon_bound X α p θ d N T hN ω)
    rw [posPart_def]
    exact max_le (by linarith [neg_le_abs a]) (add_nonneg (Real.exp_pos _).le (abs_nonneg a))
  have hint : Integrable (fun ω => (L (M N ω)-a)⁺) P :=
    (hR.submartingale.sub_martingale (martingale_const F P a)).pos.integrable N
  have hh := integral_mono_ae hint (integrable_const (C+|a|))
    (Filter.Eventually.of_forall hbound)
  simpa only [integral_const,probReal_univ,one_smul] using hh

end ProSto.Basics
