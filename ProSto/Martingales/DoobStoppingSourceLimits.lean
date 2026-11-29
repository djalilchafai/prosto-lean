import ProSto.Martingales.DoobStoppingSourceProcess
import ProSto.Martingales.DoobUIStoppingExpectation

/-!
# Terminal limits for the source stopping theorem

Source: `ch-martingales.tex:doobstopping`, clauses(ii)(b) and (c)'s final
limit step. The original stopping time may be infinite on a null set of an
incomplete filtration. Only eventual equality at its finite values is used.
-/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

/-- Source eventual constancy, without totalizing the stopping time. -/
theorem source_stoppedProcess_tendsto_stoppedValue
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ) (hf : ∀ᵐ ω ∂μ, T ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => stoppedProcess X T n ω) atTop (𝓝 (stoppedValue X T ω)) := by
  filter_upwards [hf] with ω hω
  cases ht : T ω with
  | top => exact (hω ht).elim
  | coe t =>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop t] with n hn
    exact (stoppedProcess_eq_of_ge (by rw [ht]; exact_mod_cast hn)).symm

/-- UI gives source terminal integrability and L¹/integral convergence. -/
theorem source_stopping_uniformIntegrable_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (hf : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hui : UniformIntegrable (stoppedProcess X T) 1 μ) :
    Integrable (stoppedValue X T) μ ∧
    Tendsto (fun n => eLpNorm (stoppedProcess X T n - stoppedValue X T) 1 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X T ω ∂μ)) := by
  have hae := source_stoppedProcess_tendsto_stoppedValue μ X T hf
  have hi := hui.integrable_of_ae_tendsto hae
  have hlp := tendsto_Lp_finite_of_tendsto_ae (by norm_num : (1 : ℝ≥0∞) ≤ 1)
    (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hui.aestronglyMeasurable
    (memLp_one_iff_integrable.mpr hi) hui.unifIntegrable hae
  exact ⟨hi, hlp, tendsto_integral_of_L1' (stoppedValue X T)
    (Eventually.of_forall (fun n => memLp_one_iff_integrable.mp (hui.memLp n))) hlp⟩

/-- An actual integrable dominator supplies the source DCT conclusion. -/
theorem source_stopping_dominated_limit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)
    (hf : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (stoppedProcess X T n) μ)
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, ‖stoppedProcess X T n ω‖ ≤ D ω) :
    Integrable (stoppedValue X T) μ ∧
    Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X T ω ∂μ)) := by
  have hae := source_stoppedProcess_tendsto_stoppedValue μ X T hf
  have hmeas := aestronglyMeasurable_of_tendsto_ae atTop hm hae
  have hbterm : ∀ᵐ ω ∂μ, ‖stoppedValue X T ω‖ ≤ D ω := by
    filter_upwards [hf, ae_all_iff.mpr hb] with ω hω hbound
    cases ht : T ω with
    | top => exact (hω ht).elim
    | coe t =>
      have he : stoppedProcess X T t ω = stoppedValue X T ω :=
        stoppedProcess_eq_of_ge (by simp [ht])
      simpa only [he] using hbound t
  exact ⟨hD.mono' hmeas hbterm,
    tendsto_integral_of_dominated_convergence D hm hD hb hae⟩

/-- Once the source limit argument is proved, the stopped-process class
supplies its equality/inequality. Each process-class antecedent is separate. -/
theorem source_stopping_expectations_of_integral_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (T : Ω → WithTop ℕ) (hT : IsStoppingTime ℱ T)
    (hlim : Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
      (𝓝 (∫ ω, stoppedValue X T ω ∂μ))) :
    (Martingale X ℱ μ → (∫ ω, stoppedValue X T ω ∂μ) = ∫ ω, X 0 ω ∂μ) ∧
    (Submartingale X ℱ μ → (∫ ω, X 0 ω ∂μ) ≤ ∫ ω, stoppedValue X T ω ∂μ) ∧
    (Supermartingale X ℱ μ → (∫ ω, stoppedValue X T ω ∂μ) ≤ ∫ ω, X 0 ω ∂μ) := by
  have hzero : stoppedProcess X T 0 = X 0 := by
    funext ω
    exact stoppedProcess_eq_of_le (by simp)
  have hc := doobStopping_source_stopped_process μ ℱ X T hT
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have he (n : ℕ) : (∫ ω, stoppedProcess X T n ω ∂μ) = ∫ ω, X 0 ω ∂μ := by
      have h := (hc.1 hm).setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
      simpa only [setIntegral_univ, hzero] using h.symm
    have hconst : Tendsto (fun n => ∫ ω, stoppedProcess X T n ω ∂μ) atTop
        (𝓝 (∫ ω, X 0 ω ∂μ)) := by
      simpa only [he] using (tendsto_const_nhds : Tendsto
        (fun _ : ℕ => ∫ ω, X 0 ω ∂μ) atTop (𝓝 (∫ ω, X 0 ω ∂μ)))
    exact tendsto_nhds_unique hlim hconst
  · intro hs
    apply ge_of_tendsto hlim
    exact Eventually.of_forall (fun n => by
      simpa only [setIntegral_univ, hzero] using
        (hc.2.1 hs).setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ)
  · intro hs
    apply le_of_tendsto hlim
    exact Eventually.of_forall (fun n => by
      simpa only [setIntegral_univ, hzero] using
        (hc.2.2 hs).setIntegral_le (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ)

end ProSto.Martingales
