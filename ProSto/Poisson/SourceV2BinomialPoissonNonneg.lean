import ProSto.Poisson.SourceBernoulliPoissonLimitBindings

/-!
# Binomial-to-Poisson limit including the degenerate case `μ = 0`
(ch-poisson.tex, v2 lines 1089–1095, corrected source v2)

The proof of theorem `th:ber-poi` (v2, `ch-poisson.tex` lines 1089–1090) states:
“Nous avons `Bin(r_n,p_n) → Poi(μ)` si `r_n → ∞` et `r_n p_n → μ`.”
The v2 text puts no positivity hypothesis on `μ` (necessarily `μ ≥ 0`, as a limit of
`r_n p_n ≥ 0`), and the course uses `Poi(0) = δ_0`. The existing companion
`ProSto.Poisson.source_binomial_poisson_corrected` assumes `0 < μ`; the theorem below
removes that hypothesis, with the same objects (`Bin(r n, p n)`, `poissonMeasure`) and the
same form of convergence (weak convergence in `ProbabilityMeasure ℕ`). The case `μ = 0`
uses `Bin(r_n,p_n){0} = (1-p_n)^{r_n} ≥ 1 - r_n p_n → 1`. (For `μ = 0` the hypothesis
`r_n → ∞` is not even needed, but it is kept to match the source statement.)
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-- Degenerate case `μ = 0` (no hypothesis on `r_n`): if `r_n p_n → 0` then
`Bin(r_n,p_n) → Poi(0) = δ_0` weakly. -/
theorem sourceV2_binomial_poisson_zero (r : ℕ → ℕ) (p : ℕ → unitInterval)
    (hm : Tendsto (fun n => (r n : ℝ) * (p n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (Bin(r n, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure 0).toProbabilityMeasure) := by
  apply (ProSto.Appendices.sourceTotalVariation_convergence_weak _ _).mp
  refine (ProSto.Appendices.sourceTotalVariation_convergence_three _ _).1.mpr ?_
  -- atom at `0`: `(1-p_n)^{r_n} → 1`
  have h0 : Tendsto (fun n => Bin(r n, p n).real {0}) atTop (𝓝 1) := by
    simp only [binomial_real_singleton, Nat.choose_zero_right, Nat.cast_one, pow_zero,
      one_mul, Nat.sub_zero]
    have hlow : Tendsto (fun n => 1 - (r n : ℝ) * (p n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n => ?_) (fun n => ?_)
    · have h := one_add_mul_le_pow (a := -(p n : ℝ))
        (by have := (p n).2.2; linarith) (r n)
      have : (1 : ℝ) + (r n : ℝ) * -(p n : ℝ) = 1 - (r n : ℝ) * (p n : ℝ) := by ring
      rw [this, ← sub_eq_add_neg] at h
      exact h
    · exact pow_le_one₀ (by have := (p n).2.2; linarith) (by have := (p n).2.1; linarith)
  intro k
  change Tendsto (fun n => Bin(r n, p n).real {k}) atTop (𝓝 ((poissonMeasure 0).real {k}))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : (poissonMeasure 0).real {0} = 1 := by
      simp [measureReal_def, poissonMeasure_singleton]
    rw [this]; exact h0
  · have : (poissonMeasure 0).real {k} = 0 := by
      simp [measureReal_def, poissonMeasure_singleton, hk.ne']
    rw [this]
    have hup : Tendsto (fun n => 1 - Bin(r n, p n).real {0}) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n => measureReal_nonneg) (fun n => ?_)
    have hdisj : Disjoint ({k} : Set ℕ) {0} := by
      simp [hk.ne']
    have hu := measureReal_union (μ := Bin(r n, p n)) hdisj (measurableSet_singleton 0)
    have hle : Bin(r n, p n).real ({k} ∪ {0}) ≤ 1 := measureReal_le_one
    linarith

/-- Lines 1089–1090 (corrected source v2), for every limit `μ` (no positivity
hypothesis; `μ = 0` gives `Poi(0) = δ_0`): if `r_n → ∞` and `r_n p_n → μ`, then
`Bin(r_n,p_n) → Poi(μ)` weakly. -/
theorem source_binomial_poisson_corrected_nonneg (r : ℕ → ℕ) (p : ℕ → unitInterval) (μ : ℝ)
    (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ) * (p n : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun n => (Bin(r n, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal μ)).toProbabilityMeasure) := by
  rcases lt_or_ge 0 μ with hμ | hμ
  · exact source_binomial_poisson_corrected r p μ hμ hr hm
  · have hμ0 : 0 ≤ μ := ge_of_tendsto' hm
      (fun n => mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
    have he : μ = 0 := le_antisymm hμ hμ0
    subst he
    simpa using sourceV2_binomial_poisson_zero r p hm

end ProSto.Poisson
