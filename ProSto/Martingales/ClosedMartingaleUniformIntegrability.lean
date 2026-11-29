import ProSto.Martingales.ClosedMartingaleValleePoussinPotential

/-!
# Conditional expectations of one integrable variable are uniformly integrable

Source: `ch-martingales.tex:marfer`, lines 2272–2284. The singleton is UI;
construct its source Vallée–Poussin potential, apply conditional Jensen to
transfer its finite potential moment, and apply the forward potential tail
criterion. No martingale convergence result is used.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace ProSto.Martingales

/-- Translation of the source real tail criterion to Mathlib's UI predicate. -/
theorem uniformIntegrable_of_vanishing_real_tails
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (Y : ι → Ω → ℝ) (hY : ∀ i, Measurable (Y i))
    (hInt : ∀ i, Integrable (Y i) μ) (hTail : HasVanishingRealTails μ Y) :
    UniformIntegrable Y 1 μ := by
  apply uniformIntegrable_of' le_rfl ENNReal.one_ne_top
    (fun i => (hY i).stronglyMeasurable)
  intro ε hε
  by_cases hεtop : ε = ⊤
  · subst ε
    exact ⟨0, fun _ => le_top⟩
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  obtain ⟨R, hRnonneg, hR⟩ := hTail ε.toReal hεreal
  refine ⟨⟨R, hRnonneg⟩, fun i => ?_⟩
  let A : Set Ω := {ω | (⟨R, hRnonneg⟩ : ℝ≥0) ≤ ‖Y i ω‖₊}
  have hA : MeasurableSet A := by
    change MeasurableSet {ω | R ≤ |Y i ω|}
    exact measurableSet_le measurable_const (hY i).abs
  have hIndicatorInt := (hInt i).indicator hA
  have hNorm : (fun ω => ‖A.indicator (Y i) ω‖) =
      (fun ω => if R ≤ |Y i ω| then |Y i ω| else 0) := by
    funext ω
    have hcond : ((⟨R, hRnonneg⟩ : ℝ≥0) ≤ ‖Y i ω‖₊) ↔ R ≤ |Y i ω| := by
      exact NNReal.coe_le_coe.symm
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      have hh : R ≤ |Y i ω| := hcond.mp h
      simp [hh, Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem h]
      have hh : ¬ R ≤ |Y i ω| := fun hh => h (hcond.mpr hh)
      simp [hh]
  change eLpNorm (A.indicator (Y i)) 1 μ ≤ ε
  rw [← ENNReal.ofReal_toReal hεtop]
  rw [eLpNorm_one_eq_lintegral_enorm hIndicatorInt.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hIndicatorInt, hNorm]
  exact ENNReal.ofReal_le_ofReal (hR i)

/-- The source conditional Jensen argument for arbitrary sub-sigma-algebras,
starting with the actual integrability assumption on X alone. -/
theorem closedMartingale_uniformIntegrable_condExp
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : ι → MeasurableSpace Ω) (hG : ∀ i, G i ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X μ) :
    UniformIntegrable (fun i => μ[X | G i]) 1 μ := by
  let Xr := hX.aestronglyMeasurable.mk X
  have hXrmeas : Measurable Xr :=
    hX.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hXreq : X =ᵐ[μ] Xr := hX.aestronglyMeasurable.ae_eq_mk
  have hXrint : Integrable Xr μ := hX.congr hXreq
  have hSingleton : UniformIntegrable (fun _ : ℕ => Xr) 1 μ :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.mpr hXrint)
  obtain ⟨ψ, hconvex, hcont, hnonneg, hψint, hmoment, hsuper⟩ :=
    uniformIntegrable_exists_real_valleePoussin_potential μ
      (fun _ : ℕ => Xr) (fun _ => hXrmeas) hSingleton
  have hlower : LowerSemicontinuousOn ψ Set.univ := by
    apply lowerSemicontinuousOn_iff.mpr
    intro x _
    exact (hcont.lowerSemicontinuous.lowerSemicontinuousAt x).lowerSemicontinuousWithinAt _
  have hSigma (i : ι) : SigmaFinite (μ.trim (hG i)) := inferInstance
  let Y : ι → Ω → ℝ := fun i => μ[Xr | G i]
  have hYmeas (i : ι) : Measurable (Y i) :=
    (stronglyMeasurable_condExp.mono (hG i)).measurable
  have hJensen := valleePoussin_condExp_ae_le G hG hSigma
    (fun _ : ι => Xr) ψ hconvex hlower (fun _ => hXrint) (fun _ => hψint 0)
  have hYψint (i : ι) : Integrable (fun ω => ψ (Y i ω)) μ := by
    have hMeas : AEStronglyMeasurable (fun ω => ψ (Y i ω)) μ :=
      hcont.comp_aestronglyMeasurable (hYmeas i).aestronglyMeasurable
    exact integrable_condExp.mono_nonneg hMeas
      (Filter.Eventually.of_forall fun ω => hnonneg (Y i ω)) (hJensen i)
  have hYmoment (i : ι) : ∫ ω, ψ (Y i ω) ∂μ ≤ 1 := by
    exact (integral_valleePoussin_condExp_le G hG hSigma
      (fun _ : ι => Xr) ψ hconvex hlower hcont hnonneg
      (fun _ => hXrint) (fun _ => hψint 0) i).trans (hmoment 0)
  have hUITails := valleePoussin_moment_bound_has_vanishing_real_tails
    Y ψ 1 hYmeas hnonneg hYψint hYmoment (by norm_num) hsuper
  have hUI : UniformIntegrable Y 1 μ :=
    uniformIntegrable_of_vanishing_real_tails Y hYmeas
      (fun _ => integrable_condExp) hUITails
  exact hUI.ae_eq (fun i => (condExp_congr_ae hXreq).symm)

/-- Source implication (ii)→(iii), without assuming convergence of M. -/
theorem closedMartingale_uniformIntegrable_of_closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (X : Ω → ℝ) (hX : Integrable X μ)
    (hClosed : ∀ n, μ[X | ℱ n] =ᵐ[μ] M n) :
    UniformIntegrable M 1 μ :=
  (closedMartingale_uniformIntegrable_condExp μ ℱ ℱ.le X hX).ae_eq hClosed

end ProSto.Martingales
