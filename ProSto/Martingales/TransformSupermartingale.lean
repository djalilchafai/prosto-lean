import ProSto.Martingales.TransformAdapted

/-!
# Positive bounded predictable transforms of supermartingales

Source: `ch-martingales.tex`, Lemma `marpon`, item (iii), lines 353–393.
The proof uses the course's right-endpoint transform and its displayed
conditional-increment calculation. Decomposing the sum at time `n+1` into the
sum through `n` and its last term gives the one-step form of the course's
conditional expectation identity: the previous sum is `ℱ n`-measurable, and
the remaining conditional expectation is that of
`H (n+1) * (X (n+1) - X n)`. Pulling out the nonnegative predictable factor
then gives the desired one-step inequality; the standard discrete
supermartingale constructor extends it to all `i ≤ j`. Boundedness supplies
integrability of each transformed increment.

Here predictability is stated as measurability of `H (n+1)` with respect to
`ℱ n`, and boundedness is a uniform pointwise norm bound. -/

open MeasureTheory
open scoped MeasureTheory

namespace ProSto.Martingales

/-- A nonnegative, uniformly bounded predictable transform of a
supermartingale is a supermartingale. This is item (iii) of `marpon`. -/
theorem discreteTransform_supermartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (H X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hH_predictable : ∀ n, Measurable[ℱ n] (H (n + 1)))
    (hH_nonneg : ∀ n ω, 0 ≤ H (n + 1) ω)
    (C : ℝ)
    (hH_bounded : ∀ n ω, ‖H (n + 1) ω‖ ≤ C) :
    Supermartingale (fun n ω => discreteTransform H X n ω) ℱ μ := by
  let T : ℕ → Ω → ℝ := fun n ω => discreteTransform H X n ω
  let J : ℕ → Ω → ℝ := fun k ω => H k ω * (X k ω - X (k - 1) ω)

  have hX_adapted : Adapted ℱ X := hX.stronglyAdapted.adapted

  have hT_adapted : Adapted ℱ T := by
    intro n
    change Measurable[ℱ n] (fun ω => discreteTransform H X n ω)
    unfold discreteTransform
    apply Finset.measurable_fun_sum
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lower, hk_upper⟩
    have hHk : Measurable[ℱ n] (H k) := by
      have hpred := hH_predictable (k - 1)
      have hmono : ℱ (k - 1) ≤ ℱ n := ℱ.mono (Nat.le_trans (Nat.sub_le _ _) hk_upper)
      simpa [Nat.sub_add_cancel hk_lower] using hpred.mono hmono (by rfl)
    have hXk : Measurable[ℱ n] (X k) :=
      (hX_adapted.measurable_le hk_upper)
    have hXprev : Measurable[ℱ n] (X (k - 1)) :=
      hX_adapted.measurable_le (Nat.le_trans (Nat.sub_le _ _) hk_upper)
    exact hHk.mul (hXk.sub hXprev)

  have hT_stronglyAdapted : StronglyAdapted ℱ T := hT_adapted.stronglyAdapted

  have h_increment_integrable (n : ℕ) :
      Integrable (fun ω => H (n + 1) ω * (X (n + 1) ω - X n ω)) μ := by
    have hdelta : Integrable (fun ω => X (n + 1) ω - X n ω) μ :=
      (hX.integrable (n + 1)).sub (hX.integrable n)
    have hH_measurable : Measurable (H (n + 1)) :=
      (hH_predictable n).mono (ℱ.le n) (by rfl)
    have hH_strong : AEStronglyMeasurable (H (n + 1)) μ :=
      hH_measurable.aestronglyMeasurable
    have hH_bound : ∀ᵐ ω ∂μ, ‖H (n + 1) ω‖ ≤ C := ae_of_all _ (hH_bounded n)
    exact hdelta.bdd_mul hH_strong hH_bound

  have hJ_integrable (k : ℕ) (hk : 0 < k) : Integrable (J k) μ := by
    have hterm_eq : (fun ω => H ((k - 1) + 1) ω *
        (X ((k - 1) + 1) ω - X (k - 1) ω)) = J k := by
      funext ω
      have hk_succ : (k - 1) + 1 = k := by omega
      simp only [J, hk_succ]
    exact (h_increment_integrable (k - 1)).congr
      (ae_of_all _ fun ω => congrFun hterm_eq ω)

  have hJ_measurable (n k : ℕ) (hk_lower : 1 ≤ k) (hk_upper : k ≤ n) :
      Measurable[ℱ n] (J k) := by
    have hHk : Measurable[ℱ n] (H k) := by
      have hpred := hH_predictable (k - 1)
      have hmono : ℱ (k - 1) ≤ ℱ n := ℱ.mono (Nat.le_trans (Nat.sub_le _ _) hk_upper)
      simpa [Nat.sub_add_cancel hk_lower] using hpred.mono hmono (by rfl)
    have hXk : Measurable[ℱ n] (X k) := hX_adapted.measurable_le hk_upper
    have hXprev : Measurable[ℱ n] (X (k - 1)) :=
      hX_adapted.measurable_le (Nat.le_trans (Nat.sub_le _ _) hk_upper)
    change Measurable[ℱ n] (H k * (X k - X (k - 1)))
    exact hHk.mul (hXk.sub hXprev)

  have hT_integrable : ∀ n, Integrable (T n) μ := by
    intro n
    change Integrable (fun ω => ∑ k ∈ Finset.Icc 1 n, J k ω) μ
    apply integrable_finsetSum
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lower, hk_upper⟩
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk_lower
    exact hJ_integrable k hk_pos

  have h_conditional_increment (n : ℕ) :
      μ[X (n + 1) - X n | ℱ n] ≤ᵐ[μ] 0 := by
    have hsuper := hX.2.1 n (n + 1) (Nat.le_succ n)
    have hcurrent_eq :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hX.stronglyAdapted n) (hX.integrable n)
    have hcurrent : μ[X n | ℱ n] =ᵐ[μ] X n :=
      Filter.Eventually.of_forall fun ω => congrFun hcurrent_eq ω
    calc
      μ[X (n + 1) - X n | ℱ n] =ᵐ[μ] μ[X (n + 1) | ℱ n] - μ[X n | ℱ n] :=
        condExp_sub (hX.integrable (n + 1)) (hX.integrable n) _
      _ ≤ᵐ[μ] 0 := by
        filter_upwards [hsuper, hcurrent] with ω hnext hnow
        change μ[X (n + 1) | ℱ n] ω - μ[X n | ℱ n] ω ≤ 0
        rw [hnow]
        exact sub_nonpos.mpr hnext

  have h_transform_condExp_succ (n : ℕ) :
      μ[T (n + 1) | ℱ n] =ᵐ[μ]
        T n + H (n + 1) * μ[X (n + 1) - X n | ℱ n] := by
    have hsum_integrable : ∀ k ∈ Finset.Icc 1 (n + 1), Integrable (J k) μ := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lower, _⟩
      exact hJ_integrable k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_lower)
    have hsum : μ[T (n + 1) | ℱ n] =ᵐ[μ]
        ∑ k ∈ Finset.Icc 1 (n + 1), μ[J k | ℱ n] := by
      change μ[(fun ω => ∑ k ∈ Finset.Icc 1 (n + 1), J k ω) | ℱ n] =ᵐ[μ] _
      have hfun : (fun ω => ∑ k ∈ Finset.Icc 1 (n + 1), J k ω) =
          ∑ k ∈ Finset.Icc 1 (n + 1), J k := by
        funext ω
        exact (Finset.sum_apply ω (Finset.Icc 1 (n + 1)) J).symm
      rw [hfun]
      exact condExp_finsetSum hsum_integrable (ℱ n)
    have hprevious_terms : ∀ᵐ ω ∂μ,
        ∀ k ∈ Finset.Icc 1 n, μ[J k | ℱ n] ω = J k ω := by
      apply (Finset.eventually_all (Finset.Icc 1 n)).2
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lower, hk_upper⟩
      have hmeas := hJ_measurable n k hk_lower hk_upper
      have hce := condExp_of_stronglyMeasurable (ℱ.le n) hmeas.stronglyMeasurable
        (hJ_integrable k (Nat.lt_of_lt_of_le Nat.zero_lt_one hk_lower))
      exact Filter.Eventually.of_forall fun ω => congrFun hce ω
    have hH_strong : StronglyMeasurable[ℱ n] (H (n + 1)) :=
      (hH_predictable n).stronglyMeasurable
    have hH_bound : ∀ᵐ ω ∂μ, ‖H (n + 1) ω‖ ≤ C := ae_of_all _ (hH_bounded n)
    have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) hH_strong
      (hX.integrable (n + 1) |>.sub (hX.integrable n)) C hH_bound
    have hfinal :
        μ[J (n + 1) | ℱ n] =ᵐ[μ]
          H (n + 1) * μ[X (n + 1) - X n | ℱ n] := by
      exact hpull
    filter_upwards [hsum, hprevious_terms, hfinal] with ω hsumω hprevω hfinalω
    have hsumω' : μ[T (n + 1) | ℱ n] ω =
        ∑ k ∈ Finset.Icc 1 (n + 1), μ[J k | ℱ n] ω := by
      simpa only [Finset.sum_apply] using hsumω
    rw [hsumω']
    calc
      (∑ k ∈ Finset.Icc 1 (n + 1), μ[J k | ℱ n] ω) =
          (∑ k ∈ Finset.Icc 1 n, J k ω) + μ[J (n + 1) | ℱ n] ω := by
        rw [Finset.sum_Icc_succ_top (a := 1) (b := n) (f := fun k => μ[J k | ℱ n] ω)
          (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro k hk
        exact hprevω k hk
      _ = T n ω + H (n + 1) ω * μ[X (n + 1) - X n | ℱ n] ω := by
        rw [hfinalω]
        rfl

  have hT_conditional (n : ℕ) :
      μ[T (n + 1) | ℱ n] ≤ᵐ[μ] T n := by
    filter_upwards [h_transform_condExp_succ n, h_conditional_increment n]
      with ω hformula hdelta
    rw [hformula]
    change T n ω + H (n + 1) ω * μ[X (n + 1) - X n | ℱ n] ω ≤ T n ω
    have hprod := mul_nonpos_of_nonneg_of_nonpos (hH_nonneg n ω) hdelta
    linarith

  exact supermartingale_nat hT_stronglyAdapted hT_integrable hT_conditional

end ProSto.Martingales
