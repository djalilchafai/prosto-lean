import ProSto.Basics.UniformIntegrabilityValleePoussin

/-!
# Uniform integrability and convergence in probability imply convergence in L¹

Source: `ch-rappels.tex`, proof of `cvdui`, lines 936–943. Split the first
moment at the event where the error is at least a fixed positive threshold.
Uniform absolute continuity controls the event contribution, and the
complement contributes at most the threshold on a probability space.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiProbabilityToL1

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A direct form of the source's event/complement split. -/
private theorem lintegral_le_eventMoment_add_threshold
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → NNReal} (hZ : Measurable Z) (ε : NNReal) :
    ∫⁻ ω, (Z ω : ENNReal) ∂μ ≤
      ProSto.Basics.uiEventMoment μ Z {ω | ε ≤ Z ω} + (ε : ENNReal) := by
  classical
  let A : Set Ω := {ω | ε ≤ Z ω}
  let f : Ω → ENNReal := A.indicator (fun ω => (Z ω : ENNReal))
  let g : Ω → ENNReal := fun _ => (ε : ENNReal)
  have hA : MeasurableSet A := measurableSet_le measurable_const hZ
  have hf : Measurable f := (hZ.coe_nnreal_ennreal).indicator hA
  have hpoint : ∀ ω, (Z ω : ENNReal) ≤ f ω + g ω := by
    intro ω
    by_cases hω : ω ∈ A
    · simp [f, g, A, hω]
    · have hsmall : Z ω < ε := lt_of_not_ge (by simpa [A] using hω)
      have hsmall' : (Z ω : ENNReal) ≤ (ε : ENNReal) :=
        ENNReal.coe_le_coe.mpr hsmall.le
      simpa [f, g, A, Set.indicator, hω] using hsmall'
  calc
    ∫⁻ ω, (Z ω : ENNReal) ∂μ ≤ ∫⁻ ω, f ω + g ω ∂μ := lintegral_mono hpoint
    _ = (∫⁻ ω, f ω ∂μ) + ∫⁻ ω, g ω ∂μ := lintegral_add_left hf g
    _ = ProSto.Basics.uiEventMoment μ Z A + (ε : ENNReal) := by
      simp [f, g, A, ProSto.Basics.uiEventMoment, Set.indicator]

/-- If a nonnegative sequence is uniformly integrable in the source's
epsilon–delta sense and converges to zero in probability, its first moments
tend to zero. -/
theorem tendsto_lintegral_zero_of_uniformAbsoluteContinuity_and_probability
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → NNReal) (hZ : ∀ n, Measurable (Z n))
    (hUI : ProSto.Basics.HasUniformAbsoluteContinuity μ Z)
    (hprob : ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ Z n ω}) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ ω, (Z n ω : ENNReal) ∂μ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  by_cases hδtop : δ = ∞
  · refine ⟨0, fun n hn => ?_⟩
    simp [hδtop]
  · let t : NNReal := δ.toNNReal / 3
    have ht : 0 < t := by
      dsimp [t]
      exact div_pos (ENNReal.toNNReal_pos hδ.ne' hδtop) (by norm_num)
    rcases hUI.2 t ht with ⟨δA, hδA, hevent⟩
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hprob t ht)) δA hδA
    refine ⟨N, fun n hn => ?_⟩
    have hμA : μ {ω | t ≤ Z n ω} ≤ δA := hN n hn
    have hmoment : ProSto.Basics.uiEventMoment μ (Z n) {ω | t ≤ Z n ω} ≤ t :=
      hevent _ hμA n
    have hsplit := lintegral_le_eventMoment_add_threshold (μ := μ) (hZ n) t
    have hsum :
        ProSto.Basics.uiEventMoment μ (Z n) {ω | t ≤ Z n ω} + (t : ENNReal) < δ := by
      have hδfinite : δ ≠ ∞ := hδtop
      have hcast : ((δ.toNNReal : NNReal) : ENNReal) = δ :=
        ENNReal.coe_toNNReal hδfinite
      have htcast : (t : ENNReal) = δ / 3 := by
        simp [t, hcast]
      have htarget : δ / 3 + δ / 3 < δ := by
        have hpartTop : δ / 3 ≠ ∞ := by
          rw [← htcast]
          exact ENNReal.coe_ne_top
        have hleftTop : δ / 3 + δ / 3 ≠ ∞ := by simp [hpartTop]
        have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
        have hreal : (δ / 3 + δ / 3).toReal < δ.toReal := by
          rw [ENNReal.toReal_add hpartTop hpartTop]
          have hdivReal : (δ / 3).toReal = δ.toReal / 3 := by
            simp [ENNReal.toReal_div]
          rw [hdivReal]
          nlinarith [hδreal]
        exact (ENNReal.toReal_lt_toReal hleftTop hδtop).mp hreal
      rw [htcast]
      rw [htcast] at hmoment
      exact lt_of_le_of_lt (add_le_add hmoment le_rfl) htarget
    exact (lt_of_le_of_lt hsplit hsum).le

end ProSto.Basics.CVduiProbabilityToL1
