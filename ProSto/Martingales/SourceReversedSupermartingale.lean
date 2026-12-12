import ProSto.Martingales.ReverseMartingaleSourceTheorem

/-!
# Reversed super- and submartingales bounded in `L¹`

Source: `ch-martingales.tex`, lines 2657–2658 (active text of the `skipable`
block after theorem `cvmarenv`):
“ce théorème se généralise aux surmartingales et aux sous-martingales
renversées bornées dans `L¹`.”

Theorem `cvmarenv` (lines 2551–2554): a reversed martingale converges a.s. and
in `L¹` to some `X_∞ ∈ L¹`. With the course's conventions for reversed
processes (`(ℱ_n)` decreasing, `X_n` `ℱ_n`-measurable and integrable; in
negative time `Y_{-n} = X_n` the usual relation), a reversed supermartingale
satisfies `E(X_n | ℱ_{n+1}) ≤ X_{n+1}` and a reversed submartingale
`E(X_n | ℱ_{n+1}) ≥ X_{n+1}`. If moreover `sup_n E|X_n| < ∞`, then there is
`X_∞ ∈ L¹` with `X_n → X_∞` a.s. and in `L¹`.

Proof (reversed Doob decomposition). `D_k = X_{k+1} - E(X_k | ℱ_{k+1}) ≥ 0`
is `ℱ_{k+1}`-measurable with `∑_k E(D_k) = sup_N E(X_N) - E(X_0) < ∞`; the tails
`A_n = ∑_{k ≥ n} D_k` are `ℱ_n`-measurable, integrable, tend to `0` a.s. and in
`L¹`, and `M_n = X_n + A_n` is a reversed martingale, to which the accepted
`cvmarenv_source` applies.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lines 2657–2658, reversed supermartingales: a reversed supermartingale
bounded in `L¹` converges a.s. and in `L¹` to an integrable limit. -/
theorem source_reversed_supermartingale_convergence
    (G : ℕ → MeasurableSpace Ω) (hG : Antitone G) (hGle : ∀ n, G n ≤ mΩ)
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, StronglyMeasurable[G n] (X n))
    (hInt : ∀ n, Integrable (X n) μ)
    (hStep : ∀ n, μ[X n | G (n + 1)] ≤ᵐ[μ] X (n + 1))
    (hBound : BddAbove (Set.range fun n => ∫ ω, |X n ω| ∂μ)) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n - L) 1 μ) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hBound
  have hBn : ∀ n, ∫ ω, X n ω ∂μ ≤ B := fun n =>
    (integral_mono (hInt n) (hInt n).abs fun ω => le_abs_self _).trans (hB ⟨n, rfl⟩)
  set D : ℕ → Ω → ℝ := fun k => X (k + 1) - μ[X k | G (k + 1)] with hD
  have hDnn : ∀ k, ∀ᵐ ω ∂μ, 0 ≤ D k ω := fun k =>
    (hStep k).mono fun ω h => by simp only [hD, Pi.sub_apply]; linarith
  have hDint : ∀ k, Integrable (D k) μ := fun k => (hInt (k + 1)).sub integrable_condExp
  have hDmeas : ∀ k, StronglyMeasurable[G (k + 1)] (D k) := fun k =>
    (hMeas (k + 1)).sub stronglyMeasurable_condExp
  have hED : ∀ k, ∫ ω, D k ω ∂μ = ∫ ω, X (k + 1) ω ∂μ - ∫ ω, X k ω ∂μ := fun k => by
    simp only [hD, Pi.sub_apply]
    rw [integral_sub (hInt (k + 1)) integrable_condExp, integral_condExp (hGle (k + 1))]
  have hED0 : ∀ k, 0 ≤ ∫ ω, D k ω ∂μ := fun k => integral_nonneg_of_ae (hDnn k)
  -- the tails `A_n = ∑_{k ≥ n} D_k`, first in `[0,∞]`
  set Abar : ℕ → Ω → ℝ≥0∞ := fun n ω => ∑' k, ENNReal.ofReal (D (k + n) ω) with hAbar
  have hAbar_meas : ∀ n, Measurable[G n] (Abar n) := fun n =>
    @Measurable.tsum _ _ _ (G n) _ _ _ _ _ _ _ _ _ _ _ _ fun k => ENNReal.measurable_ofReal.comp
      (((hDmeas (k + n)).mono (hG (by omega : n ≤ k + n + 1))).measurable)
  have hAbar_meas' : ∀ n, Measurable (Abar n) := fun n => (hAbar_meas n).mono (hGle n) le_rfl
  have hfin0 : (∫⁻ ω, Abar 0 ω ∂μ) ≠ ∞ := by
    have h1 : (∫⁻ ω, Abar 0 ω ∂μ) = ∑' k, ENNReal.ofReal (∫ ω, D k ω ∂μ) := by
      have hm : ∀ k, AEMeasurable (fun ω => ENNReal.ofReal (D k ω)) μ := fun k =>
        (ENNReal.measurable_ofReal.comp (((hDmeas k).mono (hGle (k + 1))).measurable)).aemeasurable
      simp only [hAbar, add_zero]
      rw [lintegral_tsum hm]
      exact tsum_congr fun k => (ofReal_integral_eq_lintegral_ofReal (hDint k) (hDnn k)).symm
    rw [h1]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B - ∫ ω, X 0 ω ∂μ)) ?_
    refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hED0 k]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hED]
    rw [Finset.sum_range_sub (fun k => ∫ ω, X k ω ∂μ) N]
    linarith [hBn N]
  have hAbar_fin : ∀ᵐ ω ∂μ, Abar 0 ω ≠ ∞ :=
    (ae_lt_top (hAbar_meas' 0) hfin0).mono fun ω h => h.ne
  have hAbar_le : ∀ n ω, Abar n ω ≤ Abar 0 ω := fun n ω => by
    have h := tsum_comp_le_tsum_of_injective (f := fun k : ℕ => k + n)
      (add_left_injective n) (fun j => ENNReal.ofReal (D j ω))
    simpa only [hAbar, add_zero] using h
  have hAbar_rec : ∀ n ω, Abar n ω = ENNReal.ofReal (D n ω) + Abar (n + 1) ω := fun n ω => by
    have h := tsum_eq_zero_add' (f := fun k => ENNReal.ofReal (D (k + n) ω)) CompleteLattice.summable
    simp only [zero_add] at h
    simp only [hAbar]
    rw [h]
    congr 1
    exact tsum_congr fun k => by rw [show k + 1 + n = k + (n + 1) by omega]
  -- real tails
  set A : ℕ → Ω → ℝ := fun n ω => (Abar n ω).toReal with hA
  have hAmeas : ∀ n, StronglyMeasurable[G n] (A n) := fun n =>
    (hAbar_meas n).ennreal_toReal.stronglyMeasurable
  have hAint : ∀ n, Integrable (A n) μ := fun n =>
    integrable_toReal_of_lintegral_ne_top (hAbar_meas' n).aemeasurable
      (ne_top_of_le_ne_top hfin0 (lintegral_mono fun ω => hAbar_le n ω))
  have hArec : ∀ n, A n =ᵐ[μ] D n + A (n + 1) := fun n => by
    filter_upwards [hAbar_fin, hDnn n] with ω hω hd
    simp only [hA, Pi.add_apply]
    rw [hAbar_rec n ω, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hω (hAbar_le (n + 1) ω)), ENNReal.toReal_ofReal hd]
  -- the reversed martingale `M = X + A`
  set M : ℕ → Ω → ℝ := fun n => X n + A n with hM
  have hMmeas : ∀ n, StronglyMeasurable[G n] (M n) := fun n => (hMeas n).add (hAmeas n)
  have hMint : ∀ n, Integrable (M n) μ := fun n => (hInt n).add (hAint n)
  have hMstep : ∀ n, μ[M n | G (n + 1)] =ᵐ[μ] M (n + 1) := fun n => by
    have hcA : μ[A n | G (n + 1)] =ᵐ[μ] D n + A (n + 1) := by
      refine (condExp_congr_ae (hArec n)).trans ?_
      rw [condExp_of_stronglyMeasurable (hGle (n + 1)) ((hDmeas n).add (hAmeas (n + 1)))
        ((hDint n).add (hAint (n + 1)))]
    filter_upwards [condExp_add (hInt n) (hAint n) (G (n + 1)), hcA] with ω h1 h2
    simp only [hM, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp only [hD, Pi.sub_apply]
    ring
  obtain ⟨L, hL, hLae, hLL1⟩ := cvmarenv_source G hG hGle M hMmeas hMint hMstep
  -- `A_n → 0` a.s. and in `L¹`
  have hA0 : ∀ᵐ ω ∂μ, Tendsto (fun n => A n ω) atTop (𝓝 0) := by
    filter_upwards [hAbar_fin] with ω hω
    have h := ENNReal.tendsto_sum_nat_add (fun j => ENNReal.ofReal (D j ω))
      (by simpa [hAbar] using hω)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [ENNReal.toReal_zero] at this
    exact this
  have hAbar0 : ∀ᵐ ω ∂μ, Tendsto (fun n => Abar n ω) atTop (𝓝 0) := by
    filter_upwards [hAbar_fin] with ω hω
    exact ENNReal.tendsto_sum_nat_add (fun j => ENNReal.ofReal (D j ω))
      (by simpa [hAbar] using hω)
  have hLA : Tendsto (fun n => ∫⁻ ω, Abar n ω ∂μ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (Abar 0) hAbar_meas'
      (fun n => ae_of_all _ fun ω => hAbar_le n ω) hfin0 hAbar0
    simpa using this
  have hAL1 : Tendsto (fun n => eLpNorm (A n) 1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLA
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm]
    refine lintegral_mono fun ω => ?_
    simp only [hA]
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
    exact (hAint n).aestronglyMeasurable
  refine ⟨L, hL, ?_, ?_⟩
  · filter_upwards [hLae, hA0] with ω h1 h2
    have := h1.sub h2
    simp only [sub_zero] at this
    refine this.congr fun n => ?_
    simp only [hM, Pi.add_apply]; ring
  · have hsum := hLL1.add hAL1
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) fun n => ?_
    have heq : X n - L = (M n - L) - A n := by
      funext ω; simp only [hM, Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    exact eLpNorm_sub_le le_rfl

/-- Lines 2657–2658, reversed submartingales: a reversed submartingale
(`E(X_n | ℱ_{n+1}) ≥ X_{n+1}`) bounded in `L¹` converges a.s. and in `L¹`. -/
theorem source_reversed_submartingale_convergence
    (G : ℕ → MeasurableSpace Ω) (hG : Antitone G) (hGle : ∀ n, G n ≤ mΩ)
    (X : ℕ → Ω → ℝ) (hMeas : ∀ n, StronglyMeasurable[G n] (X n))
    (hInt : ∀ n, Integrable (X n) μ)
    (hStep : ∀ n, X (n + 1) ≤ᵐ[μ] μ[X n | G (n + 1)])
    (hBound : BddAbove (Set.range fun n => ∫ ω, |X n ω| ∂μ)) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (X n - L) 1 μ) atTop (𝓝 0) := by
  have hStep' : ∀ n, μ[(-X) n | G (n + 1)] ≤ᵐ[μ] (-X) (n + 1) := fun n => by
    filter_upwards [condExp_neg (X n) (G (n + 1)), hStep n] with ω h1 h2
    simp only [Pi.neg_apply] at h1 ⊢
    rw [h1]; simpa using h2
  have hBound' : BddAbove (Set.range fun n => ∫ ω, |(-X) n ω| ∂μ) := by
    simpa only [Pi.neg_apply, abs_neg] using hBound
  obtain ⟨L, hL, hae, hL1⟩ := source_reversed_supermartingale_convergence G hG hGle (-X)
    (fun n => (hMeas n).neg) (fun n => (hInt n).neg) hStep' hBound'
  refine ⟨-L, hL.neg, ?_, ?_⟩
  · filter_upwards [hae] with ω h
    simpa using h.neg
  · refine hL1.congr fun n => ?_
    rw [← eLpNorm_neg]
    congr 1
    funext ω; simp only [Pi.neg_apply, Pi.sub_apply]; ring

end ProSto.Martingales
