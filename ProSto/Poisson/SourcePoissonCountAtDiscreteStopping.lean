import ProSto.Poisson.SourcePoissonStoppedPath
import ProSto.Poisson.PoissonStoppingDyadicApproximation

/-! Source `strong:markov:pp`: evaluation at a bounded countably valued
stopping time is measurable in the exact natural past. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonIidPath_measurable_naturalPast {Ω : Type*}
    (E : ℕ → Ω → ℝ) (s : ℝ≥0) :
    Measurable[sourcePoissonIidPastSigma E s] (fun ω => sourcePoissonIidPath E ω s) := by
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le (⟨s, le_rfl⟩ : {u : ℝ≥0 // u ≤ s}) le_rfl

theorem sourcePoisson_count_at_countable_bounded_stop_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (S : Ω → ℝ≥0∞) (hS : IsStoppingTime (sourcePoissonNaturalFiltration E hE) S)
    (s : ℝ≥0) (hbound : ∀ ω, S ω ≤ (s : ℝ≥0∞)) (hc : (Set.range S).Countable) :
    Measurable[sourcePoissonIidPastSigma E s]
      (fun ω => sourcePoissonIidPath E ω (S ω).toNNReal) := by
  classical
  let : Countable (Set.range S) := hc.to_subtype
  have hSm : Measurable[sourcePoissonIidPastSigma E s] S := hS.measurable_of_le hbound
  have hval (r : Set.range S) : Measurable[sourcePoissonIidPastSigma E s]
      (fun ω => sourcePoissonIidPath E ω r.val.toNNReal) := by
    obtain ⟨ω, hω⟩ := r.prop
    have hb : r.val ≤ (s : ℝ≥0∞) := hω ▸ hbound ω
    have hr : r.val.toNNReal ≤ s := by
      simpa only [ENNReal.toNNReal_coe] using ENNReal.toNNReal_mono ENNReal.coe_ne_top hb
    exact (sourcePoissonIidPath_measurable_naturalPast E _).mono
      (sourcePoissonIidPastSigma_mono E hr) le_rfl
  intro D hD
  have he : (fun ω => sourcePoissonIidPath E ω (S ω).toNNReal) ⁻¹' D =
      ⋃ r : Set.range S, {ω | S ω = r.val} ∩ (fun ω => sourcePoissonIidPath E ω r.val.toNNReal) ⁻¹' D := by
    ext ω
    constructor
    · intro h
      exact Set.mem_iUnion.mpr ⟨⟨S ω, ⟨ω, rfl⟩⟩, rfl, h⟩
    · intro h
      obtain ⟨r, hr, hDω⟩ := Set.mem_iUnion.mp h
      change sourcePoissonIidPath E ω (S ω).toNNReal ∈ D
      change sourcePoissonIidPath E ω r.val.toNNReal ∈ D at hDω
      rw [hr]
      exact hDω
  rw [he]
  exact MeasurableSet.iUnion fun r => (measurableSet_eq_fun hSm measurable_const).inter (hD.preimage (hval r))

end ProSto.Poisson
