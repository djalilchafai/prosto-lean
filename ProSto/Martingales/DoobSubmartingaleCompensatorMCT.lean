import ProSto.Martingales.DoobSubmartingaleCompensator
import ProSto.Martingales.DoobPositiveSupermartingaleIncreasingPartLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Monotone convergence for the Doob compensator in `doobsousmartborL1`

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1868–1872.
Once the nonnegative compensator `Aₙ` is increasing and its expectations are
bounded by `C`, the source applies monotone convergence. The limit is encoded
in `ENNReal`; its almost-surely finite `toReal` representative is integrable,
ready for the real-valued conditional expectation in the next source step.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- From the source properties `A₀=0`, `Aₙ≤Aₙ₊₁` almost surely, and
`E[Aₙ]≤C`, monotone convergence yields an integrable real representative of
`A∞ = supₙ Aₙ` with expectation at most `C`. The measurability and
integrability hypotheses are the properties supplied by the finite Doob
compensator construction. -/
theorem doobCompensator_mct_integrable_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (A : ℕ → Ω → ℝ) (C : ℝ)
    (hCNonneg : 0 ≤ C)
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmeasurable : ∀ n, Measurable (A n))
    (hAintegrable : ∀ n, Integrable (A n) μ)
    (hAmono : ∀ᵐ ω ∂μ, Monotone (fun n => A n ω))
    (hAexpectationBound : ∀ n, ∫ ω, A n ω ∂μ ≤ C) :
    (∀ᵐ ω ∂μ, doobPositiveAInfinity A ω < ∞) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop
      (𝓝 ((doobPositiveAInfinity A ω).toReal))) ∧
    Integrable (fun ω => (doobPositiveAInfinity A ω).toReal) μ ∧
    ∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ ≤ C := by
  classical
  have hAnonneg (n : ℕ) : 0 ≤ᵐ[μ] fun ω => A n ω := by
    filter_upwards [hAmono] with ω hmono
    have h := hmono (Nat.zero_le n)
    simpa [hA0 ω] using h
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (A n ω)
  have hfMeasurable (n : ℕ) : Measurable (f n) :=
    ENNReal.measurable_ofReal.comp (hAmeasurable n)
  have hfMonotone : ∀ᵐ ω ∂μ, Monotone (fun n => f n ω) := by
    filter_upwards [hAmono] with ω hmono
    intro i j hij
    exact ENNReal.ofReal_le_ofReal (hmono hij)
  have hfTendsto (ω : Ω) (hω : Monotone (fun n => f n ω)) :
      Tendsto (fun n => f n ω) atTop (𝓝 (doobPositiveAInfinity A ω)) := by
    simpa [f, doobPositiveAInfinity] using tendsto_atTop_iSup hω
  have hfTendstoAE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => f n ω) atTop (𝓝 (doobPositiveAInfinity A ω)) := by
    filter_upwards [hfMonotone] with ω hω
    exact hfTendsto ω hω
  have hMCT : Tendsto (fun n => ∫⁻ ω, f n ω ∂μ) atTop
      (𝓝 (∫⁻ ω, doobPositiveAInfinity A ω ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hfMeasurable n).aemeasurable) hfMonotone hfTendstoAE
  have hfIntegralBound (n : ℕ) :
      ∫⁻ ω, f n ω ∂μ ≤ ENNReal.ofReal C := by
    rw [show f n = fun ω => ENNReal.ofReal (A n ω) by rfl]
    calc
      ∫⁻ ω, ENNReal.ofReal (A n ω) ∂μ =
          ENNReal.ofReal (∫ ω, A n ω ∂μ) := by
            exact (ofReal_integral_eq_lintegral_ofReal (hAintegrable n)
              (hAnonneg n)).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hAexpectationBound n)
  have hAInfinityBound :
      ∫⁻ ω, doobPositiveAInfinity A ω ∂μ ≤ ENNReal.ofReal C :=
    le_of_tendsto hMCT (Filter.Eventually.of_forall hfIntegralBound)
  have hAInfinityMeasurable : Measurable (doobPositiveAInfinity A) := by
    unfold doobPositiveAInfinity
    exact Measurable.iSup fun n => hfMeasurable n
  have hAInfinityFinite : ∀ᵐ ω ∂μ, doobPositiveAInfinity A ω < ∞ :=
    ae_lt_top hAInfinityMeasurable
      (ne_of_lt (lt_of_le_of_lt hAInfinityBound ENNReal.ofReal_lt_top))
  have hAInfinityRealMeasurable :
      Measurable (fun ω => (doobPositiveAInfinity A ω).toReal) :=
    ENNReal.measurable_toReal.comp hAInfinityMeasurable
  have hAInfinityRealNonneg :
      0 ≤ᵐ[μ] fun ω => (doobPositiveAInfinity A ω).toReal := by
    filter_upwards with ω
    exact ENNReal.toReal_nonneg
  have hEmbedding :
      (fun ω => ENNReal.ofReal (doobPositiveAInfinity A ω).toReal) =ᵐ[μ]
        doobPositiveAInfinity A := by
    filter_upwards [hAInfinityFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hRealIntegrable :
      Integrable (fun ω => (doobPositiveAInfinity A ω).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hAInfinityRealMeasurable.aestronglyMeasurable hAInfinityRealNonneg).1
    apply ne_of_lt
    rw [lintegral_congr_ae hEmbedding]
    exact lt_of_le_of_lt hAInfinityBound ENNReal.ofReal_lt_top
  have hRealBound :
      ∫ ω, (doobPositiveAInfinity A ω).toReal ∂μ ≤ C := by
    have hRealEq := ofReal_integral_eq_lintegral_ofReal
      hRealIntegrable hAInfinityRealNonneg
    have hENNBound :
        ∫⁻ ω, ENNReal.ofReal (doobPositiveAInfinity A ω).toReal ∂μ ≤
          ENNReal.ofReal C := by
      rw [lintegral_congr_ae hEmbedding]
      exact hAInfinityBound
    have hToReal := ENNReal.toReal_mono (ENNReal.ofReal_ne_top)
      (le_trans (le_of_eq hRealEq) hENNBound)
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hAInfinityRealNonneg),
      ENNReal.toReal_ofReal hCNonneg] at hToReal
  have hRealTendsto : ∀ᵐ ω ∂μ,
      Tendsto (fun n => A n ω) atTop
        (𝓝 ((doobPositiveAInfinity A ω).toReal)) := by
    filter_upwards [hAInfinityFinite, hAmono, ae_all_iff.mpr hAnonneg]
      with ω hfinite hmono hnonneg
    have hENN := hfTendsto ω (by
      intro i j hij
      exact ENNReal.ofReal_le_ofReal (hmono hij))
    have htoReal := (ENNReal.tendsto_toReal hfinite.ne).comp hENN
    apply htoReal.congr'
    filter_upwards with n
    simp [f, ENNReal.toReal_ofReal (hnonneg n)]
  exact ⟨hAInfinityFinite, hRealTendsto, hRealIntegrable, hRealBound⟩

end ProSto.Martingales
