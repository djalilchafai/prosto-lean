import ProSto.Martingales.TransformAdapted

/-!
# Predictable transforms of martingales

Source: `ch-martingales.tex`, Lemma `marpon`, item (ii), proof lines 348–393.
The discrete stochastic integral is the course's sum
`(H·X)_n = ∑_{k=1}^n H_k (X_k - X_{k-1})`. The proof below first checks
adaptedness and integrability, then conditions the full finite sum. The terms
with `k ≤ n` are measurable at time `n`; the final term `k = n + 1` is handled
separately. Predictability makes `H_{n+1}` measurable at time `n`, so it can
be pulled out of the conditional expectation, where the martingale property
of `X` makes the remaining increment have mean zero.

Lean's discrete predictable-process convention is `IsStronglyPredictable`;
in particular `H (n+1)` is strongly measurable for `ℱ n`. Boundedness is a
uniform pointwise norm bound. The probability assumption from the source
supplies the finite-measure hypothesis used to extend the one-step identities
to the all-times martingale definition.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- A bounded predictable transform of a martingale is a martingale. The proof
conditions the full finite sum: all terms through `n` are `ℱ n`-measurable,
while the `n+1` term has conditional mean zero. `martingale_nat` only packages
the resulting one-step identities into the all-times martingale definition. -/
theorem predictable_bounded_transform_is_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (H X : ℕ → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ H)
    (hH_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C)
    (hX : Martingale X ℱ μ) :
    Martingale (fun n ω ↦ discreteTransform H X n ω) ℱ μ := by
  classical
  obtain ⟨C, hC_nonneg, hC⟩ := hH_bounded
  have hterm_integrable (k : ℕ) (hk : 1 ≤ k) :
      Integrable (fun ω ↦ H k ω * (X k ω - X (k - 1) ω)) μ := by
    have hΔ : Integrable (fun ω ↦ X k ω - X (k - 1) ω) μ :=
      (hX.integrable k).sub (hX.integrable (k - 1))
    have hH_meas : StronglyMeasurable[ℱ (k - 1)] (H k) := by
      simpa [Nat.sub_add_cancel hk] using hH.measurable_add_one (k - 1)
    exact hΔ.bdd_mul (hH_meas.mono (ℱ.le (k - 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hC k ω)
  have hZ_integrable (n : ℕ) :
      Integrable (fun ω ↦ discreteTransform H X n ω) μ := by
    unfold discreteTransform
    exact integrable_finsetSum _ fun k hk ↦
      hterm_integrable k (Finset.mem_Icc.mp hk).1
  have hH_adapted : Adapted ℱ H := fun n ↦ (hH.stronglyAdapted n).measurable
  have hX_adapted : Adapted ℱ X := fun n ↦ (hX.stronglyAdapted n).measurable
  have hZ_adapted : StronglyAdapted ℱ (fun n ω ↦ discreteTransform H X n ω) := by
    intro n
    exact (discreteTransform_adapted ℱ H X hH_adapted hX_adapted n).stronglyMeasurable
  let term (k : ℕ) (ω : Ω) : ℝ := H k ω * (X k ω - X (k - 1) ω)
  have hterm_measurable_le (n k : ℕ) (hk : k ∈ Finset.Icc 1 n) :
      StronglyMeasurable[ℱ n] (term k) := by
    rcases Finset.mem_Icc.mp hk with ⟨hk_lower, hk_upper⟩
    have hHk : StronglyMeasurable[ℱ n] (H k) := by
      have h := hH.measurable_add_one (k - 1)
      have h' : StronglyMeasurable[ℱ (k - 1)] (H k) := by
        simpa [Nat.sub_add_cancel hk_lower] using h
      exact h'.mono (ℱ.mono (Nat.sub_le k 1 |>.trans hk_upper))
    have hXk : StronglyMeasurable[ℱ n] (X k) :=
      (hX.stronglyAdapted k).mono (ℱ.mono hk_upper)
    have hXprev : StronglyMeasurable[ℱ n] (X (k - 1)) :=
      (hX.stronglyAdapted (k - 1)).mono
        (ℱ.mono (Nat.sub_le k 1 |>.trans hk_upper))
    exact hHk.mul (hXk.sub hXprev)
  have hpast_cond (n : ℕ) :
      μ[(fun ω ↦ ∑ k ∈ Finset.Icc 1 n, term k ω) | ℱ n] =ᵐ[μ]
        (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, term k ω) := by
    have hsum_integrable : ∀ k ∈ Finset.Icc 1 n, Integrable (term k) μ := by
      intro k hk
      exact hterm_integrable k (Finset.mem_Icc.mp hk).1
    have hsum_cond := condExp_finsetSum (s := Finset.Icc 1 n) (f := term)
      hsum_integrable (ℱ n)
    have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.Icc 1 n, term k ω) =
        ∑ k ∈ Finset.Icc 1 n, term k := by
      funext ω
      simp
    rw [hsum_eq]
    have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 n,
        μ[term k | ℱ n] ω = term k ω := by
      rw [Finset.eventually_all]
      intro k hk
      exact Filter.Eventually.of_forall fun ω ↦ congrFun
        (condExp_of_stronglyMeasurable (ℱ.le n) (hterm_measurable_le n k hk)
          (hsum_integrable k hk)) ω
    calc
      μ[∑ k ∈ Finset.Icc 1 n, term k | ℱ n] =ᵐ[μ]
          ∑ k ∈ Finset.Icc 1 n, μ[term k | ℱ n] := hsum_cond
      _ =ᵐ[μ] ∑ k ∈ Finset.Icc 1 n, term k := by
        filter_upwards [hall] with ω hallω
        simpa using Finset.sum_congr rfl fun k hk ↦ hallω k hk
  have hlast_cond (n : ℕ) :
      μ[term (n + 1) | ℱ n] =ᵐ[μ] 0 := by
    have hΔ_integrable : Integrable (fun ω ↦ X (n + 1) ω - X n ω) μ :=
      (hX.integrable (n + 1)).sub (hX.integrable n)
    have hΔ_cond :
        μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] =ᵐ[μ] 0 := by
      have hnext := hX.condExp_ae_eq (show n ≤ n + 1 by omega)
      have hnow : μ[X n | ℱ n] =ᵐ[μ] X n :=
        Filter.Eventually.of_forall fun ω ↦ congrFun
          (condExp_of_stronglyMeasurable (ℱ.le n)
            (hX.stronglyAdapted n) (hX.integrable n)) ω
      calc
        μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] =ᵐ[μ]
            μ[X (n + 1) | ℱ n] - μ[X n | ℱ n] :=
          condExp_sub (hX.integrable (n + 1)) (hX.integrable n) (ℱ n)
        _ =ᵐ[μ] X n - X n := hnext.sub hnow
        _ =ᵐ[μ] 0 := by filter_upwards with ω; simp
    have hHnext : StronglyMeasurable[ℱ n] (H (n + 1)) := by
      simpa using hH.measurable_add_one n
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := ℱ n) hHnext
      (hterm_integrable (n + 1) (by omega)) hΔ_integrable
    calc
      μ[term (n + 1) | ℱ n] =ᵐ[μ]
          H (n + 1) * μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] := hpull
      _ =ᵐ[μ] 0 := by
        filter_upwards [hΔ_cond] with ω hω
        simp [hω]
  have hfull_sum (n : ℕ) :
      (fun ω ↦ discreteTransform H X (n + 1) ω) =
        (fun ω ↦ discreteTransform H X n ω) + term (n + 1) := by
    funext ω
    simp [discreteTransform, term, Finset.sum_Icc_succ_top]
  have hfull_cond (n : ℕ) :
      μ[(fun ω ↦ discreteTransform H X (n + 1) ω) | ℱ n] =ᵐ[μ]
        (fun ω ↦ discreteTransform H X n ω) := by
    rw [hfull_sum]
    calc
      μ[(fun ω ↦ discreteTransform H X n ω) + term (n + 1) | ℱ n] =ᵐ[μ]
          μ[fun ω ↦ discreteTransform H X n ω | ℱ n] + μ[term (n + 1) | ℱ n] :=
        condExp_add (hZ_integrable n) (hterm_integrable (n + 1) (by omega)) (ℱ n)
      _ =ᵐ[μ] (fun ω ↦ discreteTransform H X n ω) + 0 := hpast_cond n |>.add (hlast_cond n)
      _ =ᵐ[μ] (fun ω ↦ discreteTransform H X n ω) := by filter_upwards with ω; simp
  exact martingale_nat hZ_adapted hZ_integrable (fun n ↦ (hfull_cond n).symm)

end ProSto.Martingales
