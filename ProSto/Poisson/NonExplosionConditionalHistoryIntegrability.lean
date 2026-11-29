import ProSto.Poisson.NonExplosionConditionalHistoryAssembly
import ProSto.Poisson.ExponentialFiniteExpectation

/-!
# Integrability of the finite-history Laplace identity

Source: `ch-poisson.tex:1519–1525`. The transform is defined directly from the
source prefix `T_{n+1} = ∑_{k≤n} U_k`, so no separate integrand-identification
hypothesis is needed. Exponential conditional laws give nonnegative clocks
on each positive history; the countable covering partition transports this
to the whole probability space. This bounds the transform by one. The
history-constant product is likewise bounded by one from `θ>0` and positive
rates, so both integrability inputs to the conditional-expectation assembly
are derived here.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

private noncomputable def selectedIntegrabilityHistoryFiber {Ω κ : Type*}
    (fiber : κ → Set Ω) (J : Set κ) (i : κ) : Set Ω :=
  by classical exact if i ∈ J then fiber i else ∅

/-- The source-defined transform of the sum of the first `n+1` holding times
is integrable, as are the history-constant conditional products. -/
theorem nonexpl_condExp_eq_of_finiteHistoryLaws_integrable
    {Ω κ : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω)
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    [Countable κ] (fiber : κ → Set Ω)
    (hFiberMeas : ∀ i, MeasurableSet[m] (fiber i))
    (hDisjoint : Pairwise (Function.onFun Disjoint fiber))
    (hCover : (⋃ i, fiber i) = Set.univ)
    (hGeneration : ∀ s, MeasurableSet[m] s →
      ∃ J : Set κ, s = ⋃ i, selectedIntegrabilityHistoryFiber fiber J i)
    (n : ℕ) (U : Fin (n + 1) → Ω → ℝ)
    (hUMeas : ∀ k, Measurable[m₀] (U k))
    (rate : κ → Fin (n + 1) → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hRate : ∀ i k, 0 < rate i k)
    (hLaw : ∀ i, μ (fiber i) ≠ 0 → ∀ k,
      HasLaw (U k) (expMeasure (rate i k))
        (@finiteHistoryMeasure Ω m₀ μ (fiber i)))
    (hIndep : ∀ i, μ (fiber i) ≠ 0 →
      iIndepFun U (@finiteHistoryMeasure Ω m₀ μ (fiber i)))
    (g : Ω → ℝ)
    (hConst : ∀ i ω, ω ∈ fiber i →
      g ω = ∏ k : Fin (n + 1), (1 + θ / rate i k)⁻¹) :
    μ[(fun ω => Real.exp (-θ * ∑ k : Fin (n + 1), U k ω)) | m] =ᵐ[μ] g := by
  classical
  have hFiberAmbient (i : κ) : MeasurableSet[m₀] (fiber i) :=
    hm (fiber i) (hFiberMeas i)

  have hU_nonneg (k : Fin (n + 1)) : 0 ≤ᵐ[μ] U k := by
    let B : Set Ω := {ω | U k ω < 0}
    have hBmeas : MeasurableSet[m₀] B := by
      dsimp [B]
      exact measurableSet_lt (hUMeas k) measurable_const
    have hFiberBadNull (i : κ) : μ (fiber i ∩ B) = 0 := by
      by_cases hi : μ (fiber i) ≠ 0
      · have hLocal : 0 ≤ᵐ[@finiteHistoryMeasure Ω m₀ μ (fiber i)] U k :=
          @exponential_law_nonnegative_ae Ω m₀
            (@finiteHistoryMeasure Ω m₀ μ (fiber i)) (U k) (rate i k) (hLaw i hi k)
        have hLocalRestrict : 0 ≤ᵐ[μ.restrict (fiber i)] U k := by
          change 0 ≤ᵐ[((μ (fiber i))⁻¹) • (@Measure.restrict Ω m₀ μ (fiber i))] U k at hLocal
          have hInvNe : (μ (fiber i))⁻¹ ≠ 0 := by
            intro hzero
            have hnorm := ENNReal.inv_mul_cancel hi (measure_ne_top μ (fiber i))
            rw [hzero] at hnorm
            simp at hnorm
          exact (Measure.ae_ennreal_smul_measure_iff hInvNe).mp hLocal
        have hBadRestrict : (@Measure.restrict Ω m₀ μ (fiber i)) B = 0 := by
          have hBad := ae_iff.mp hLocalRestrict
          simpa [B, Set.mem_ofPred_eq, not_le] using hBad
        calc
          μ (fiber i ∩ B) = μ (B ∩ fiber i) := by rw [Set.inter_comm]
          _ = (@Measure.restrict Ω m₀ μ (fiber i)) B := by
            rw [Measure.restrict_apply hBmeas]
          _ = 0 := hBadRestrict
      · have hNull : μ (fiber i) = 0 := by simpa using hi
        apply le_antisymm
        · exact measure_mono Set.inter_subset_left |>.trans_eq hNull
        · exact bot_le
    have hBadUnion : B = ⋃ i, fiber i ∩ B := by
      ext ω
      constructor
      · intro hω
        have hω' : ω ∈ ⋃ i, fiber i := by rw [hCover]; simp
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω'
        exact Set.mem_iUnion.mpr ⟨i, ⟨hi, hω⟩⟩
      · intro hω
        obtain ⟨i, ⟨_, hω⟩⟩ := Set.mem_iUnion.mp hω
        exact hω
    have hBadNull : μ B = 0 := by
      rw [hBadUnion]
      exact measure_iUnion_null hFiberBadNull
    exact (ae_iff).2 (by simpa [B, Set.mem_ofPred_eq, not_le] using hBadNull)

  let f : Ω → ℝ := fun ω => Real.exp (-θ * ∑ k : Fin (n + 1), U k ω)
  have hfMeas : Measurable[m₀] f := by
    dsimp [f]
    apply Real.measurable_exp.comp
    apply measurable_const.mul
    exact Finset.measurable_sum Finset.univ (fun k _ => hUMeas k)
  have hAllNonneg : ∀ᵐ ω ∂μ, ∀ k : Fin (n + 1), 0 ≤ U k ω :=
    ae_all_iff.mpr hU_nonneg
  have hfBound : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ 1 := by
    filter_upwards [hAllNonneg] with ω hω
    have hsum : 0 ≤ ∑ k : Fin (n + 1), U k ω :=
      Finset.sum_nonneg fun k _ => hω k
    dsimp [f]
    change |Real.exp (-θ * ∑ k : Fin (n + 1), U k ω)| ≤ 1
    rw [abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [mul_nonneg hθ.le hsum]
  have hf : Integrable f μ := by
    apply Integrable.mono'
      (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ)
      hfMeas.aestronglyMeasurable
    filter_upwards [hfBound] with ω hω
    simpa using hω

  let value : κ → ℝ := fun i =>
    ∏ k : Fin (n + 1), (1 + θ / rate i k)⁻¹
  have hFactorNonneg (i : κ) (k : Fin (n + 1)) :
      0 ≤ (1 + θ / rate i k)⁻¹ := by
    apply inv_nonneg.mpr
    exact add_nonneg zero_le_one (div_nonneg hθ.le (hRate i k).le)
  have hFactorLeOne (i : κ) (k : Fin (n + 1)) :
      (1 + θ / rate i k)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have hdiv : 0 ≤ θ / rate i k := div_nonneg hθ.le (hRate i k).le
    linarith
  have hgMeas : Measurable[m] g := by
    apply measurable_of_countable_history_constant m fiber hFiberMeas hCover
      value g
    intro i ω hω
    exact (hConst i ω hω)
  have hgAmbient : Measurable[m₀] g := by
    intro s hs
    exact hm (g ⁻¹' s) (hgMeas hs)
  have hgBound : ∀ ω, ‖g ω‖ ≤ 1 := by
    intro ω
    have hω : ω ∈ ⋃ i, fiber i := by rw [hCover]; simp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    rw [hConst i ω hi]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun k _ => hFactorNonneg i k)]
    exact Finset.prod_le_one₀ (fun k _ => hFactorNonneg i k)
      (fun k _ => hFactorLeOne i k)
  have hg : Integrable g μ := by
    apply Integrable.mono'
      (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ)
      hgAmbient.aestronglyMeasurable
    filter_upwards with ω
    simpa using hgBound ω

  exact @nonexpl_condExp_eq_of_finiteHistoryLaws Ω κ m₀ μ m inferInstance hm
    inferInstance inferInstance fiber hFiberMeas
    hDisjoint hCover (by
      intro s hs
      obtain ⟨J, hJ⟩ := hGeneration s hs
      refine ⟨J, ?_⟩
      change s = ⋃ i, (if i ∈ J then fiber i else ∅) at hJ
      change s = ⋃ i, (if i ∈ J then fiber i else ∅)
      exact hJ) n U rate θ hθ hRate hLaw hIndep f g hf hg
    rfl hConst

end ProSto.Poisson
