import ProSto.Brownian.SourceDyadicBoundedStopping

/-! The capped first-hit exponential and its dominated limit on the original
French scalar Brownian space, lines 802–813. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- As the real cap tends to infinity, the capped exponentials are uniformly
bounded by exp(ca) and eventually equal the actual first-hit exponential on
almost every path. Their common mean one passes to the limit. -/
theorem IsFrenchSourceBrownian.first_hit_exponential_dominated_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    let X := fun t ω => B t ω 0
    let T := brownianLevelHittingTime X a
    let M := fun (t : ℝ≥0) ω => Real.exp (c * X t ω - c ^ 2 * (t : ℝ) / 2)
    let C := fun (R : ℝ≥0) ω => M (min (T ω) R).toNNReal ω
    let H := fun ω => M (T ω).toNNReal ω
    (∀ R, Integrable (C R) P ∧ ∫ ω, C R ω ∂P = 1) ∧
      (∀ᵐ ω ∂P, ∀ R, ‖C R ω‖ ≤ Real.exp (c*a)) ∧
      (∀ᵐ ω ∂P, ∀ᶠ R in atTop, C R ω = H ω) ∧
      Tendsto (fun R => ∫ ω, C R ω ∂P) atTop (𝓝 (∫ ω, H ω ∂P)) ∧
      (Integrable H P ∧ ∫ ω, H ω ∂P = 1) ∧
      (∀ᵐ ω ∂P, T ω < ⊤ ∧ X (T ω).toNNReal ω = a) := by
  let X := fun t ω => B t ω 0
  let T := brownianLevelHittingTime X a
  let M := fun (t : ℝ≥0) ω => Real.exp (c * X t ω - c ^ 2 * (t : ℝ) / 2)
  let C := fun (R : ℝ≥0) ω => M (min (T ω) R).toNNReal ω
  let H := fun ω => M (T ω).toNNReal ω
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hmean (R : ℝ≥0) : ∫ ω, C R ω ∂P = 1 :=
    (hB.capped_hit_dyadic_optional_stopping h0 F hF a c R).2.2
  have integrable_of_mean {g : Ω → ℝ} (hg : ∫ ω, g ω ∂P = 1) : Integrable g P := by
    by_contra h
    simp [integral_undef h] at hg
  have hb : ∀ᵐ ω ∂P, ∀ R, ‖C R ω‖ ≤ Real.exp (c*a) := by
    filter_upwards [hX.cont, h0] with ω hcont hz
    have hstart : X 0 ω = 0 := by simp [X, hz]
    exact fun R => brownian_stopped_exponential_bound X a ω hcont (hstart ▸ ha) c hc R
  have hhit : ∀ᵐ ω ∂P, T ω < ⊤ ∧ X (T ω).toNNReal ω = a :=
    (brownianLevelHittingTime_finite_ae hX hm).mono fun ω hω => hω a
  have hev : ∀ᵐ ω ∂P, ∀ᶠ R in atTop, C R ω = H ω := by
    filter_upwards [hhit] with ω hω
    filter_upwards [eventually_ge_atTop (T ω).toNNReal] with R hR
    have hle : T ω ≤ (R : ℝ≥0∞) := by
      simpa only [ENNReal.coe_toNNReal hω.1.ne] using ENNReal.coe_le_coe.mpr hR
    simp only [C, H, min_eq_left hle]
  have hlim : Tendsto (fun R => ∫ ω, C R ω ∂P) atTop (𝓝 (∫ ω, H ω ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (c*a))
    · exact .of_forall fun R => (integrable_of_mean (hmean R)).aestronglyMeasurable
    · exact .of_forall fun R => hb.mono fun ω hω => hω R
    · exact integrable_const _
    · exact hev.mono fun ω hω => tendsto_const_nhds.congr' (hω.mono fun R he => he.symm)
  have hfinal : ∫ ω, H ω ∂P = 1 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (.of_forall fun R => (hmean R).symm))
  exact ⟨fun R => ⟨integrable_of_mean (hmean R), hmean R⟩, hb, hev, hlim,
    ⟨integrable_of_mean hfinal, hfinal⟩, hhit⟩

end ProSto.Brownian
