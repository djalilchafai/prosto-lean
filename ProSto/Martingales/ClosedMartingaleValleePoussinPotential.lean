import ProSto.Martingales.DoobStoppedProcessValléePoussinSource

/-!
# The source real Vallée–Poussin potential from UI

Source: `ch-martingales.tex:marfer`, lines 2272–2284, and the source
construction in `ch-rappels.tex:ui`. Extract the potential construction already
used for stopped martingales, without any martingale structure, so it can be
applied to an integrable singleton in the closed-martingale argument.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace ProSto.Martingales

/-- The source constructed even convex superlinear potential, with a common
finite potential moment, for a measurable real UI sequence. -/
theorem uniformIntegrable_exists_real_valleePoussin_potential
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ)
    (hMmeas : ∀ n, Measurable (M n))
    (hUI : UniformIntegrable M 1 μ) :
    ∃ ψ : ℝ → ℝ,
      ConvexOn ℝ Set.univ ψ ∧ Continuous ψ ∧
      (∀ x, 0 ≤ ψ x) ∧
      (∀ n, Integrable (fun ω => ψ (M n ω)) μ) ∧
      (∀ n, ∫ ω, ψ (M n ω) ∂μ ≤ 1) ∧
      (∀ c : ℝ, 0 < c → ∃ R : ℝ, 0 ≤ R ∧
        ∀ x : ℝ, R ≤ |x| → |x| ≤ c * ψ x) := by
  let X : ℕ → Ω → ℝ≥0 := fun n ω => ‖M n ω‖₊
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
  exact ⟨ψ, hψconvex, hψcontinuous, hψnonneg, hψint, hψmoment, hψsuperlinear⟩

end ProSto.Martingales
