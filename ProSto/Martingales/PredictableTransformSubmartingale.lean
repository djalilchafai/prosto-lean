import ProSto.Martingales.TransformAdapted

/-!
# Positive predictable transforms of submartingales

Source: `ch-martingales.tex`, Lemma `marpon`, item (iv), proof lines 359–389.
The discrete stochastic integral is the course's sum
`(H·X)_n = ∑_{k=1}^n H_k (X_k - X_{k-1})`. The proof below first checks
adaptedness and integrability, then computes the conditional expectation of the full sum, splitting the terms already
present at time `n` from the new `k=n+1` term. Predictability makes `H_{n+1}` measurable at time `n`,
so it can be pulled out of the conditional expectation. The submartingale
property of `X` makes the remaining conditional expectation nonnegative.

Lean's discrete predictable-process convention is `IsStronglyPredictable`;
in particular `H (n+1)` is strongly measurable for `ℱ n`. Boundedness is a
uniform pointwise norm bound. The probability assumption from the source
supplies the finite-measure hypothesis used by the one-step submartingale
criterion. For the full-sum calculation, the finite sum through `n+1` is split
into the sum through `n` (all terms with `k ≤ n`, measurable at time `n`) and
the final term `k=n+1`.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Reindex the course's sum over times `1,…,n` by `j = k - 1`. -/
private theorem discreteTransform_eq_range
    {Ω : Type*} (H X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    discreteTransform H X n ω =
      ∑ j ∈ Finset.range n, H (j + 1) ω * (X (j + 1) ω - X j ω) := by
  unfold discreteTransform
  apply Finset.sum_bij (fun k hk => k - 1)
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    have ha' := Finset.mem_Icc.mp ha
    have hb' := Finset.mem_Icc.mp hb
    omega
  · intro b hb
    have hb' := Finset.mem_range.mp hb
    refine ⟨b + 1, ?_, ?_⟩
    · simp only [Finset.mem_Icc]
      omega
    · simp
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hkpos : 1 ≤ k := hk'.1
    have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
    simp [hsub]


/-- A bounded positive predictable transform of a submartingale is a
submartingale. The proof computes the conditional expectation of the whole
finite sum and splits off its new `k=n+1` summand, as in the calculation for
`marpon`, item (iv), `ch-martingales.tex:375–389`. -/
theorem predictable_bounded_positive_transform_is_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (H X : ℕ → Ω → ℝ)
    (hH : IsStronglyPredictable ℱ H)
    (hH_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C)
    (hH_nonneg : ∀ n ω, 0 ≤ H n ω)
    (hX : Submartingale X ℱ μ) :
    Submartingale (discreteTransform H X) ℱ μ := by
  classical
  obtain ⟨C, hC_nonneg, hC⟩ := hH_bounded
  let Z := discreteTransform H X
  have hterm_integrable (k : ℕ) :
      Integrable (fun ω ↦ H (k + 1) ω * (X (k + 1) ω - X k ω)) μ := by
    have hΔ : Integrable (fun ω ↦ X (k + 1) ω - X k ω) μ :=
      (hX.integrable (k + 1)).sub (hX.integrable k)
    exact hΔ.bdd_mul ((hH.measurable_add_one k).mono (ℱ.le k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ hC (k + 1) ω)
  have hZ_integrable (n : ℕ) : Integrable (Z n) μ := by
    change Integrable (discreteTransform H X n) μ
    have heq : discreteTransform H X n = fun ω =>
        ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω) := by
      funext ω
      exact discreteTransform_eq_range H X n ω
    rw [heq]
    convert (integrable_finsetSum' (Finset.range n) fun k _ => hterm_integrable k) using 1
    funext ω
    exact (Finset.sum_apply ω (Finset.range n)
      (fun k ω => H (k + 1) ω * (X (k + 1) ω - X k ω))).symm
  have hZ_adapted : StronglyAdapted ℱ Z := by
    intro n
    have heq : Z n = fun ω =>
        ∑ k ∈ Finset.range n, H (k + 1) ω * (X (k + 1) ω - X k ω) := by
      funext ω
      exact discreteTransform_eq_range H X n ω
    have hsum : StronglyMeasurable[ℱ n]
        (∑ k ∈ Finset.range n, fun ω => H (k + 1) ω * (X (k + 1) ω - X k ω)) := by
      refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hk_succ : k + 1 ≤ n := Nat.succ_le_of_lt hk
      have hk_le : k ≤ n := Nat.le_trans (Nat.le_succ k) hk_succ
      have hH_meas : StronglyMeasurable[ℱ n] (H (k + 1)) :=
        (hH.measurable_add_one k).mono (ℱ.mono hk_le)
      have hXnext : StronglyMeasurable[ℱ n] (X (k + 1)) :=
        (hX.stronglyAdapted (k + 1)).mono (ℱ.mono hk_succ)
      have hXprev : StronglyMeasurable[ℱ n] (X k) :=
        (hX.stronglyAdapted k).mono (ℱ.mono hk_le)
      exact hH_meas.mul (hXnext.sub hXprev)
    have hfun : (∑ k ∈ Finset.range n, fun ω =>
        H (k + 1) ω * (X (k + 1) ω - X k ω)) =
        (fun ω => ∑ k ∈ Finset.range n,
          H (k + 1) ω * (X (k + 1) ω - X k ω)) := by
      funext ω
      exact Finset.sum_apply ω (Finset.range n)
        (fun k ω => H (k + 1) ω * (X (k + 1) ω - X k ω))
    rw [heq, ← hfun]
    exact hsum
  have hZ_cond (n : ℕ) : Z n ≤ᵐ[μ] μ[Z (n + 1) | ℱ n] := by
    have hrec : Z (n + 1) = fun ω ↦
        Z n ω + H (n + 1) ω * (X (n + 1) ω - X n ω) := by
      funext ω
      have hincrement :
          discreteTransform H X (n + 1) ω - discreteTransform H X n ω =
            H (n + 1) ω * (X (n + 1) ω - X n ω) := by
        rw [discreteTransform_eq_range H X (n + 1) ω,
          discreteTransform_eq_range H X n ω]
        simp [Finset.sum_range_succ]
      linarith
    rw [hrec]
    have hΔ_integrable : Integrable (fun ω ↦ X (n + 1) ω - X n ω) μ :=
      (hX.integrable (n + 1)).sub (hX.integrable n)
    have hΔ_cond :
        0 ≤ᵐ[μ] μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] :=
      hX.condExp_sub_nonneg (Nat.le_succ n)
    have hpull := condExp_mul_of_stronglyMeasurable_left
      (m := ℱ n) (hH.measurable_add_one n)
      (hterm_integrable n) hΔ_integrable
    have hpull' :
        μ[fun ω ↦ H (n + 1) ω * (X (n + 1) ω - X n ω) | ℱ n] =ᵐ[μ]
          H (n + 1) * μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] := by
      convert hpull using 1
    have hprevious_sum_measurable : StronglyMeasurable[ℱ n] (Z n) :=
      hZ_adapted n
    have hfull_cond := condExp_add (hZ_integrable n) (hterm_integrable n) (ℱ n)
    have hprevious_cond : μ[Z n | ℱ n] =ᵐ[μ] Z n :=
      Filter.Eventually.of_forall fun ω =>
        congrFun (condExp_of_stronglyMeasurable (ℱ.le n) hprevious_sum_measurable
          (hZ_integrable n)) ω
    filter_upwards [hfull_cond, hprevious_cond, hpull', hΔ_cond] with ω hadd hprev hpullω hΔω
    have hsum_cond : μ[Z n + (fun ω ↦ H (n + 1) ω *
        (X (n + 1) ω - X n ω)) | ℱ n] ω =
        Z n ω + H (n + 1) ω * μ[fun ω ↦ X (n + 1) ω - X n ω | ℱ n] ω := by
      rw [hadd]
      simp only [Pi.add_apply, Pi.mul_apply, hprev, hpullω]
    change Z n ω ≤ μ[Z n + (fun ω ↦ H (n + 1) ω *
      (X (n + 1) ω - X n ω)) | ℱ n] ω
    rw [hsum_cond]
    exact le_add_of_nonneg_right (mul_nonneg (hH_nonneg (n + 1) ω) hΔω)
  exact submartingale_nat hZ_adapted hZ_integrable hZ_cond

end ProSto.Martingales
