import ProSto.Martingales.DoobStoppedProcessValléePoussin
import ProSto.Basics.UIValleePoussinAssembly

/-!
# Source uniform-integrability input for the stopped-process Vallée–Poussin proof

Source: `ch-martingales.tex:623–626`, using the Vallée–Poussin construction
from `ch-rappels.tex`. This module starts from Mathlib's probability-theory
`UniformIntegrable` hypothesis, translates it to the course's NNReal tail
criterion, and lifts the source's NNReal potential to a real convex potential
on signed martingale values. It then supplies that potential to the stopped
conditional-Jensen theorem proved in the companion module.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace ProSto.Martingales

/-- The Mathlib tail estimate for a norm indicator is exactly the source's
tail-integral criterion for the NNReal norms. -/
theorem mathlibUniformIntegrable_norm_has_source_tailCriterion
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hUI : UniformIntegrable X 1 μ)
    (hXmeas : ∀ i, Measurable (X i)) :
    ProSto.Basics.UIValleePoussinConstruction.TailCriterion μ
      (fun i ω => ‖X i ω‖₊) := by
  intro ε hε
  obtain ⟨R, hR⟩ := hUI.spec one_ne_zero ENNReal.one_ne_top
    (show (ε : ℝ≥0∞) > 0 by exact ENNReal.coe_pos.mpr hε)
  refine ⟨R, ?_⟩
  intro i
  have hset : MeasurableSet {ω | R ≤ ‖X i ω‖₊} :=
    measurableSet_le measurable_const (hXmeas i).nnnorm
  have hindicator : AEStronglyMeasurable
      ({ω | R ≤ ‖X i ω‖₊}.indicator (X i)) μ :=
    (hUI.aestronglyMeasurable i).indicator hset
  have hEq :
      ProSto.Basics.UIValleePoussinConstruction.tailIntegral μ
        (fun ω => ‖X i ω‖₊) R =
        eLpNorm ({ω | R ≤ ‖X i ω‖₊}.indicator (X i)) 1 μ := by
    unfold ProSto.Basics.UIValleePoussinConstruction.tailIntegral
    rw [eLpNorm_one_eq_lintegral_enorm hindicator]
    apply lintegral_congr
    intro ω
    by_cases hω : R ≤ ‖X i ω‖₊
    · have hmem : ω ∈ {ω : Ω | R ≤ ‖X i ω‖₊} := hω
      simp only [hω, Set.indicator_of_mem hmem]
      exact (enorm_eq_nnnorm (X i ω)).symm
    · have hnot : ω ∉ {ω : Ω | R ≤ ‖X i ω‖₊} := hω
      simp only [hω, Set.indicator_of_notMem hnot]
      simp
  calc
    ProSto.Basics.UIValleePoussinConstruction.tailIntegral μ
        (fun ω => ‖X i ω‖₊) R =
        eLpNorm ({ω | R ≤ ‖X i ω‖₊}.indicator (X i)) 1 μ := hEq
    _ ≤ ε := hR i

/-- The real-valued even extension of the source potential. -/
noncomputable def realAbsValleePoussinPotential
    (φ : ℝ≥0 → ℝ≥0) (x : ℝ) : ℝ := (φ ‖x‖₊ : ℝ)

/-- A monotone convex NNReal potential remains convex after composition with
the absolute value, which is the source-compatible extension to signed data. -/
theorem convexOn_realAbsValleePoussinPotential
    (φ : ℝ≥0 → ℝ≥0) (hmono : Monotone φ)
    (hconvex : ProSto.Basics.UIValleePoussinConstruction.ConvexNNReal φ) :
    ConvexOn ℝ Set.univ (realAbsValleePoussinPotential φ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let aN : ℝ≥0 := ⟨a, ha⟩
  let bN : ℝ≥0 := ⟨b, hb⟩
  have habN : aN + bN = 1 := by
    apply Subtype.ext
    exact_mod_cast hab
  have haN : aN ≤ 1 := by
    calc
      aN ≤ aN + bN := le_add_of_nonneg_right bN.property
      _ = 1 := habN
  have hsub : 1 - aN = bN := by
    rw [← habN]
    exact add_tsub_cancel_left _ _
  have hnorm : ‖a * x + b * y‖₊ ≤ aN * ‖x‖₊ + bN * ‖y‖₊ := by
    apply NNReal.coe_le_coe.mp
    have hreal : ‖a * x + b * y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc
        ‖a * x + b * y‖ ≤ ‖a * x‖ + ‖b * y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_mul, norm_mul]
          simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact_mod_cast hreal
  have hsource := hconvex aN ‖x‖₊ ‖y‖₊ haN
  have hpotential := le_trans (hmono hnorm) (by simpa [hsub] using hsource)
  change (φ ‖a * x + b * y‖₊ : ℝ) ≤
    a * (φ ‖x‖₊ : ℝ) + b * (φ ‖y‖₊ : ℝ)
  exact_mod_cast hpotential

/-- The source result, now starting from Mathlib's uniform integrability of
the martingale. The source-built convex potential is lifted from `NNReal` to
signed real variables, and the companion theorem supplies the stopped-time
conditional-expectation identity and Jensen step. -/
theorem stoppedMartingale_ui_of_mathlibUniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hUI : UniformIntegrable M 1 μ) :
    IsUniformlyIntegrableReal μ (fun n ω => stoppedAt M T n ω) := by
  let X : ℕ → Ω → ℝ≥0 := fun n ω => ‖M n ω‖₊
  have hMmeas (n : ℕ) : Measurable (M n) :=
    (hM.stronglyAdapted n).measurable.mono (ℱ.le n) le_rfl
  have hXmeas (n : ℕ) : Measurable (X n) := by
    exact (hMmeas n).nnnorm
  have hTail : ProSto.Basics.UIValleePoussinConstruction.TailCriterion μ X :=
    mathlibUniformIntegrable_norm_has_source_tailCriterion hUI hMmeas
  let τ : ℕ → ℝ≥0 :=
    ProSto.Basics.UIValleePoussinConstruction.threshold μ X hTail
  have hτ : ∀ n : ℕ, (n + 1 : ℝ≥0) ≤ τ n :=
    fun n => ProSto.Basics.UIValleePoussinConstruction.threshold_ge_index μ X hTail n
  let φNN : ℝ≥0 → ℝ≥0 :=
    ProSto.Basics.UIValleePoussinConstruction.sourcePotentialNN τ
  have hsourceProperties :=
    ProSto.Basics.UIValleePoussinConstruction.tailCriterion_implies_sourcePotential_with_properties
      hXmeas hTail
  have hφNNconvex :
      ProSto.Basics.UIValleePoussinConstruction.ConvexNNReal φNN := by
    simpa [φNN, τ] using hsourceProperties.2.1
  have hφNNmono : Monotone φNN := by
    exact ProSto.Basics.UIValleePoussinConstruction.sourcePotentialNN_monotone τ hτ
  let ψ : ℝ → ℝ := realAbsValleePoussinPotential φNN
  have hψconvex : ConvexOn ℝ Set.univ ψ := by
    simpa [ψ] using convexOn_realAbsValleePoussinPotential φNN hφNNmono hφNNconvex
  have hψcontinuous : Continuous ψ :=
    continuousOn_univ.mp (hψconvex.continuousOn isOpen_univ)
  have hψlower : LowerSemicontinuousOn ψ Set.univ := by
    apply lowerSemicontinuousOn_iff.mpr
    intro x hx
    exact hψcontinuous.lowerSemicontinuous.lowerSemicontinuousAt x |>.lowerSemicontinuousWithinAt
      Set.univ
  have hψnonneg : ∀ x, 0 ≤ ψ x := by
    intro x
    exact_mod_cast (show (0 : ℝ≥0) ≤ φNN ‖x‖₊ from bot_le)
  have hφNNmeas : Measurable φNN := by
    exact ProSto.Basics.UIValleePoussinConstruction.sourcePotentialNN_measurable τ
  have hPotentialMeas (n : ℕ) :
      AEMeasurable (fun ω => ((φNN (X n ω) : ℝ≥0) : ℝ≥0∞)) μ :=
    ((hφNNmeas.comp (hXmeas n)).coe_nnreal_ennreal).aemeasurable
  have hPotentialBound (n : ℕ) :
      ∫⁻ ω, ((φNN (X n ω) : ℝ≥0) : ℝ≥0∞) ∂μ ≤ 1 := by
    calc
      ∫⁻ ω, ((φNN (X n ω) : ℝ≥0) : ℝ≥0∞) ∂μ =
          ∫⁻ ω, ProSto.Basics.UIValleePoussinConstruction.sourcePotential τ (X n ω) ∂μ := by
        apply lintegral_congr
        intro ω
        exact (ProSto.Basics.UIValleePoussinConstruction.sourcePotential_eq_coe_nnreal
          τ hτ (X n ω)).symm
      _ ≤ 1 :=
        ProSto.Basics.UIValleePoussinConstruction.sourcePotential_integral_le_one
          hXmeas hTail n
  have hψint (n : ℕ) : Integrable (fun ω => ψ (M n ω)) μ := by
    have hfinite :
        (∫⁻ ω, ((φNN (X n ω) : ℝ≥0) : ℝ≥0∞) ∂μ) ≠ ∞ := by
      exact ne_of_lt (lt_of_le_of_lt (hPotentialBound n) ENNReal.one_lt_top)
    have htoReal := integrable_toReal_of_lintegral_ne_top (hPotentialMeas n) hfinite
    have hEq :
        (fun ω => (((φNN (X n ω) : ℝ≥0) : ℝ≥0∞).toReal)) =
          fun ω => ψ (M n ω) := by
      funext ω
      simp [ψ, realAbsValleePoussinPotential, X]
    rw [hEq] at htoReal
    exact htoReal
  have hψmoment (n : ℕ) : ∫ ω, ψ (M n ω) ∂μ ≤ 1 := by
    have hnonneg : 0 ≤ᵐ[μ] fun ω => ψ (M n ω) :=
      Filter.Eventually.of_forall fun ω => hψnonneg (M n ω)
    have hEq :
        (fun ω => ENNReal.ofReal (ψ (M n ω))) =
          fun ω => ((φNN (X n ω) : ℝ≥0) : ℝ≥0∞) := by
      funext ω
      simp [ψ, realAbsValleePoussinPotential, X]
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hψint n) hnonneg]
    rw [hEq]
    simpa using hPotentialBound n
  have hψsuperlinear : ∀ c : ℝ, 0 < c → ∃ R : ℝ, 0 ≤ R ∧
      ∀ x : ℝ, R ≤ |x| → |x| ≤ c * ψ x := by
    intro c hc
    let cNN : ℝ≥0 := ⟨c, hc.le⟩
    have hcNN : 0 < cNN := by exact_mod_cast hc
    obtain ⟨R, hR⟩ :=
      ProSto.Basics.UIValleePoussinConstruction.sourcePotentialNN_superlinear τ hτ cNN hcNN
    refine ⟨R, by positivity, ?_⟩
    intro x hx
    have hxNN : R ≤ ‖x‖₊ := by exact_mod_cast hx
    have hbound := hR ‖x‖₊ hxNN
    change |x| ≤ c * (φNN ‖x‖₊ : ℝ)
    exact_mod_cast hbound
  exact stoppedMartingale_has_vanishing_real_tails_of_valleePoussin
    μ ℱ M hM T hT ψ 1 hψconvex hψlower hψcontinuous hψnonneg hψint hψmoment
    (by norm_num) hψsuperlinear

end ProSto.Martingales
