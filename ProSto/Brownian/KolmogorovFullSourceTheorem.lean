import ProSto.Brownian.KolmogorovMeasurableHolderConstant
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Literal source `kolcon`: same-space continuous modification, simultaneous
local subcritical Hölder paths, and actual measurable random Hölder constants.
Finite nonnegative expectations are represented by integrable norm moments
and their bounds, so no totalized Bochner-integral loophole is used. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

structure SourceKolmogorovModification
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure Ω) (X Y : ℝ≥0 → Ω → E) (p ε : ℝ) : Prop where
  measurable : ∀ t, Measurable (Y t)
  continuous : ∀ ω, Continuous (fun t => Y t ω)
  ae_eq : ∀ t, Y t =ᵐ[P] X t
  holder_paths : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ε/p →
    ∃ C : ℝ≥0, ∀ s t : ℝ≥0, s ≤ T → t ≤ T → edist (Y s ω) (Y t ω) ≤ C*edist s t^γ
  random_holder_constant : ∀ T : ℝ≥0, ∀ γ : ℝ, 0 < γ → γ < ε/p →
    ∃ C : Ω → ℝ≥0, Measurable C ∧ ∀ᵐ ω ∂P,
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T → edist (Y s ω) (Y t ω) ≤ C ω*edist s t^γ

/-- Full conclusion from the nonnegative moment formulation of the source hypothesis. -/
theorem kolcon_full_nonnegative_moments
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε : ℝ) (hp : 1 ≤ p) (hε : 0 < ε) (c : ℝ≥0) (hc : 0 < c)
    (hX : ∀ t, Measurable (X t))
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∃ Y : ℝ≥0 → Ω → E, SourceKolmogorovModification P X Y p ε := by
  obtain ⟨Y, hYm, hYc, hYeq, hYHolder⟩ :=
    kolcon_global_continuous_modification_holder_paths P X p ε hp hε c hc hX hm hbound
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hXD (s t : ℝ≥0) : AEMeasurable (fun ω => edist (X s ω) (X t ω)) P := by
    have hh : AEMeasurable (fun ω => (edist (X s ω) (X t ω)^p)^(1/p)) P :=
      ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hm s t)
    simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] using hh
  have hYD (s t : ℝ≥0) : AEMeasurable (fun ω => edist (Y s ω) (Y t ω)) P := by
    apply (hXD s t).congr
    filter_upwards [hYeq s, hYeq t] with ω hs ht
    simp only [hs, ht]
  refine ⟨Y, ⟨hYm, hYc, hYeq, hYHolder, ?_⟩⟩
  intro T γ hγ hγlt
  let W : Iic T → Ω → E := fun u ω => Y u ω
  have hWc (ω : Ω) : Continuous (fun u => W u ω) := (hYc ω).comp continuous_subtype_val
  have hWm (s t : Iic T) : AEMeasurable (fun ω => edist (W s ω) (W t ω)) P := hYD s t
  have hWH : ∀ᵐ ω ∂P, ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun u => W u ω) := by
    filter_upwards [hYHolder] with ω hω
    obtain ⟨C, hC⟩ := hω T γ hγ hγlt
    refine ⟨C, fun s t => ?_⟩
    rw [Real.coe_toNNReal _ hγ.le]
    exact hC s t s.2 t.2
  obtain ⟨C, hCm, hC⟩ := kolcon_measurable_holder_constant P W γ hγ hWc hWm hWH
  refine ⟨C, hCm, ?_⟩
  filter_upwards [hC] with ω hω
  intro s t hs ht
  have hh := hω (⟨s, hs⟩ : Iic T) (⟨t, ht⟩ : Iic T)
  rw [Real.coe_toNNReal _ hγ.le] at hh
  exact hh

/-- Original norm/expectation version of kolcon. Integrability makes explicit
the finiteness already asserted by the source's finite nonnegative expectation
bound; it is not a Gaussian, continuity, or modification premise. -/
theorem kolcon_full_source_theorem
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → E)
    (p ε c : ℝ) (hp : 1 ≤ p) (hε : 0 < ε) (hc : 0 < c)
    (hX : ∀ t, Measurable (X t))
    (hMoment : ∀ s t : ℝ≥0,
      Integrable (fun ω => ‖X s ω-X t ω‖^p) P ∧
      (∫ ω, ‖X s ω-X t ω‖^p ∂P) ≤ c * |(s : ℝ)-(t : ℝ)| ^ (1+ε)) :
    ∃ Y : ℝ≥0 → Ω → E, SourceKolmogorovModification P X Y p ε := by
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hcNN : 0 < cNN := hc
  have hceq : ENNReal.ofReal c = (cNN : ℝ≥0∞) := by
    change ENNReal.ofReal (cNN : ℝ) = _
    exact ENNReal.ofReal_coe_nnreal
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hpow (s t : ℝ≥0) : (fun ω => edist (X s ω) (X t ω)^p) =
      (fun ω => ENNReal.ofReal (‖X s ω-X t ω‖^p)) := by
    funext ω
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  have hm (s t : ℝ≥0) : AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P := by
    rw [hpow]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hMoment s t).1.aestronglyMeasurable.aemeasurable
  apply kolcon_full_nonnegative_moments P X p ε hp hε cNN hcNN hX hm
  intro s t
  rw [hpow, ← ofReal_integral_eq_lintegral_ofReal (hMoment s t).1
    (Filter.Eventually.of_forall (fun ω => Real.rpow_nonneg (norm_nonneg _) _)),
    ← hceq, edist_dist, NNReal.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ 1+ε),
    ← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hMoment s t).2

end ProSto.Brownian
