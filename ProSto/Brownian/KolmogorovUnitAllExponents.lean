import ProSto.Brownian.KolmogorovContinuousVersions
import Mathlib.Data.Rat.Denumerable

/-! Source `kolcon`, unit-interval all-exponent endpoint. Countably many
rational exponents and indistinguishability give one modification with all
subcritical Hölder exponents simultaneously. -/
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem kolcon_unit_all_exponents
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (X : ℝ≥0 → Ω → E) (p ε : ℝ) (hp : 0 < p) (hε : 0 < ε)
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hX : ∀ t, Measurable (X t))
    (hm : ∀ s t, AEMeasurable (fun ω => edist (X s ω) (X t ω)^p) P)
    (hbound : ∀ s t, (∫⁻ ω, edist (X s ω) (X t ω)^p ∂P) ≤ c*(edist s t)^(1+ε)) :
    ∃ Y : unitInterval → Ω → E, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous (fun t => Y t ω)) ∧
      (∀ t, Y t =ᵐ[P] X (kolconUnitTime t)) ∧
      (∀ᵐ ω ∂P, ∀ γ : ℝ, 0 < γ → γ < ε/p →
        ∃ C : ℝ≥0, HolderWith C γ.toNNReal (fun t => Y t ω)) := by
  let γ0 := ε/(2*p)
  have hγ0 : 0 < γ0 := by dsimp [γ0]; positivity
  have hgap0 : γ0*p < ε := by
    have he : γ0*p = ε/2 := by dsimp [γ0]; field_simp
    rw [he]
    linarith
  obtain ⟨Y, hYm, hYc, hYeq, hYHolder⟩ :=
    kolcon_unit_holder_modification P X p ε γ0 hp hε hγ0 hgap0 c hc hX hm hbound
  have hrat (q : ℚ) : ∀ᵐ ω ∂P, 0 < (q : ℝ) → (q : ℝ) < ε/p →
      ∃ C : ℝ≥0, HolderWith C (q : ℝ).toNNReal (fun t => Y t ω) := by
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < ε/p
    · have hgap : (q : ℝ)*p < ε := (lt_div_iff₀ hp).mp hq.2
      obtain ⟨Z, hZm, hZc, hZeq, hZHolder⟩ :=
        kolcon_unit_holder_modification P X p ε q hp hε hq.1 hgap c hc hX hm hbound
      have heq := kolcon_continuous_versions_indistinguishable P Y Z
        (Filter.Eventually.of_forall hYc) (Filter.Eventually.of_forall hZc)
        (fun t => (hYeq t).trans (hZeq t).symm)
      filter_upwards [heq] with ω hω
      intro _ _
      obtain ⟨C, hC⟩ := hZHolder ω
      refine ⟨C, ?_⟩
      simpa only [hω] using hC
    · exact Filter.Eventually.of_forall (fun ω hpos hlt => (hq ⟨hpos, hlt⟩).elim)
  refine ⟨Y, hYm, hYc, hYeq, ?_⟩
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  intro γ hγ hγlt
  obtain ⟨q, hγq, hqmax⟩ := exists_rat_btwn hγlt
  obtain ⟨C, hC⟩ := hω q (hγ.trans hγq) hqmax
  refine ⟨C, fun s t => ?_⟩
  have hh := hC s t
  rw [Real.coe_toNNReal _ (hγ.trans hγq).le] at hh
  rw [Real.coe_toNNReal _ hγ.le]
  have hd : edist s t ≤ (1 : ℝ≥0∞) := by
    rw [edist_dist]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (kolconUnit_dist_le_one s t)
  exact hh.trans (by gcongr 1; exact ENNReal.rpow_le_rpow_of_exponent_ge hd hγq.le)

end ProSto.Brownian
