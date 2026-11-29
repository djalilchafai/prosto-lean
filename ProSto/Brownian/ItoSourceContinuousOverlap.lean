import ProSto.Brownian.ItoSourceCompactHorizonIdentification

/-! Countable dense-time comparison turns actual continuous modifications
into simultaneous pathwise agreement. Restriction to a deterministic
initial interval is derived by continuous clamping. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_continuous_indistinguishable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R S : ℝ≥0 → Ω → ℝ)
    (hR : ∀ᵐ ω ∂P, Continuous (fun t => R t ω))
    (hS : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (heq : ∀ t, R t =ᵐ[P] S t) : ∀ᵐ ω ∂P, ∀ t, R t ω=S t ω := by
  obtain ⟨D,hD,hdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hq : ∀ᵐ ω ∂P, ∀ t ∈ D, R t ω=S t ω := (ae_ball_iff hD).mpr (fun t _ => heq t)
  filter_upwards [hR,hS,hq] with ω hr hs hω
  exact fun t => congrFun (Continuous.ext_on hdense hr hs hω) t

lemma itoSource_continuous_overlap
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (R S : ℝ≥0 → Ω → ℝ) (U : ℝ≥0)
    (hR : ∀ᵐ ω ∂P, Continuous (fun t => R t ω))
    (hS : ∀ᵐ ω ∂P, Continuous (fun t => S t ω))
    (heq : ∀ t, t ≤ U → R t =ᵐ[P] S t) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ U → R t ω=S t ω := by
  have hc : Continuous (fun t : ℝ≥0 => min t U) := continuous_id.min continuous_const
  have hRc : ∀ᵐ ω ∂P, Continuous (fun t => R (min t U) ω) := hR.mono (fun ω hω => hω.comp hc)
  have hSc : ∀ᵐ ω ∂P, Continuous (fun t => S (min t U) ω) := hS.mono (fun ω hω => hω.comp hc)
  have hh := itoSource_continuous_indistinguishable P (fun t => R (min t U))
    (fun t => S (min t U)) hRc hSc (fun t => heq _ (min_le_right t U))
  filter_upwards [hh] with ω hω t ht
  simpa only [min_eq_left ht] using hω t

end
end ProSto.Brownian
