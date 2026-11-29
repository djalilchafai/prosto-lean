import ProSto.Martingales.IIDEmpiricalSourceReverseRepresentation

/-! ch-martingales.tex lines 2496–2548: definition of a reversed martingale
and Example `marenviid` (empirical mean of iid integrable variables).

Indexing convention (as in the imported accepted modules): the Lean variable
`Z k` is the source `Z_{k+1}`, and the Lean index `n` of `iidSourceBlockSum`,
`iidSourceMean`, `iidSourceEmpiricalSigma` is the source index `n+1`; thus
`iidSourceMean Z n = S_{n+1}/(n+1)` and
`iidSourceEmpiricalSigma Z n = σ(S_{n+1}, Z_{n+2}, Z_{n+3}, …)`.
The source-indexed process with `X_0 = X_1`, `F_0 = F_1` is
`sourceEmpiricalX`, `sourceEmpiricalF` below. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace ProSto.Martingales
noncomputable section

/-! ### Definition (lines 2496–2505) -/

/-- The source definition of a reversed martingale, unfolded: a decreasing
sequence of sub-σ-algebras of `F`, `X_n ∈ L¹(F_n)`, and
`E(X_n | F_{n+1}) = X_{n+1}` (a.s.). -/
theorem source_reversed_martingale_def
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (G : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) :
    SourceReverseMartingale G X μ ↔
      (Antitone G ∧ (∀ n, G n ≤ mΩ)) ∧
      ∀ n, (StronglyMeasurable[G n] (X n) ∧ Integrable (X n) μ) ∧
        μ[X n | G (n+1)] =ᵐ[μ] X (n+1) := by
  constructor
  · intro h
    exact ⟨⟨h.decreasing, h.le_ambient⟩, fun n => ⟨⟨h.measurable n, h.integrable n⟩, h.step n⟩⟩
  · rintro ⟨⟨hd, hle⟩, h⟩
    exact ⟨hd, hle, fun n => (h n).1.1, fun n => (h n).1.2, fun n => (h n).2⟩

/-! ### The three σ-algebras of line 2513 -/

/-- `σ(X_n, X_{n+1}, …)` (Lean index shifted by one). -/
@[instance_reducible] def sourceAveragesSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ m ∈ Set.Ici n, MeasurableSpace.comap (iidSourceMean Z m) inferInstance

/-- `σ(S_n, S_{n+1}, …)` (Lean index shifted by one). -/
@[instance_reducible] def sourcePartialsSigma {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ m ∈ Set.Ici n, MeasurableSpace.comap (iidSourceBlockSum Z m) inferInstance

theorem sourcePartialsSigma_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) {n m : ℕ} (h : n ≤ m) :
    Measurable[sourcePartialsSigma Z n] (iidSourceBlockSum Z m) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun m (_ : m ∈ Set.Ici n) =>
    MeasurableSpace.comap (iidSourceBlockSum Z m) inferInstance) m h)

theorem sourceAveragesSigma_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) {n m : ℕ} (h : n ≤ m) :
    Measurable[sourceAveragesSigma Z n] (iidSourceMean Z m) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun m (_ : m ∈ Set.Ici n) =>
    MeasurableSpace.comap (iidSourceMean Z m) inferInstance) m h)

theorem iidSourceEmpiricalSigma_blockSum_measurable {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) :
    Measurable[iidSourceEmpiricalSigma Z n] (iidSourceBlockSum Z n) :=
  Measurable.of_comap_le le_sup_left

/-- Line 2513: `σ(X_n, X_{n+1}, …) = σ(S_n, S_{n+1}, …) = σ(S_n, Z_{n+1}, Z_{n+2}, …)`,
for an arbitrary real sequence (no probabilistic hypothesis is needed). -/
theorem source_empirical_sigma_identities {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) :
    sourceAveragesSigma Z n = sourcePartialsSigma Z n ∧
      sourcePartialsSigma Z n = iidSourceEmpiricalSigma Z n := by
  constructor
  · apply le_antisymm
    · refine iSup₂_le fun m hm => ?_
      apply Measurable.comap_le
      exact (sourcePartialsSigma_measurable Z hm).div_const _
    · refine iSup₂_le fun m hm => ?_
      apply Measurable.comap_le
      have he : iidSourceBlockSum Z m = fun ω => ((m+1 : ℕ) : ℝ) * iidSourceMean Z m ω := by
        funext ω
        simp only [iidSourceMean]
        field_simp
      rw [he]
      exact (sourceAveragesSigma_measurable Z hm).const_mul _
  · apply le_antisymm
    · refine iSup₂_le fun m hm => ?_
      apply Measurable.comap_le
      have hm' : n ≤ m := hm
      induction m, hm' using Nat.le_induction with
      | base => exact iidSourceEmpiricalSigma_blockSum_measurable Z n
      | succ m hnm ih =>
        rw [iidSourceBlockSum_succ]
        exact (ih hnm).add ((iidSourceFutureSigma_coordinate Z n (m+1) (by omega)).mono
          le_sup_right le_rfl)
    · apply sup_le
      · exact (sourcePartialsSigma_measurable Z le_rfl).comap_le
      · refine iSup₂_le fun k hk => ?_
        apply Measurable.comap_le
        have hk' : n+1 ≤ k := hk
        obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
        have he : Z (j+1) = iidSourceBlockSum Z (j+1) - iidSourceBlockSum Z j := by
          rw [iidSourceBlockSum_succ]; abel
        rw [he]
        exact (sourcePartialsSigma_measurable Z (by omega)).sub
          (sourcePartialsSigma_measurable Z (by omega))

/-- Line 2515: by definition `X_n ∈ L¹(F_n)`. -/
theorem source_empirical_mean_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : ℕ→Ω→ℝ) (hint : ∀ k, Integrable (Z k) μ) (n : ℕ) :
    StronglyMeasurable[iidSourceEmpiricalSigma Z n] (iidSourceMean Z n) ∧
      Integrable (iidSourceMean Z n) μ :=
  ⟨(iidSourceMean_measurable Z n).stronglyMeasurable, iidSourceMean_integrable Z hint n⟩

/-! ### The enlargement property `*` (lines 2535–2544) -/

/-- Lines 2535–2541: if `G'` is independent of `σ(σ(U) ∪ G)` then
`E(U | σ(G ∪ G')) = E(U | G)`. -/
theorem source_condExp_enlargement
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (U : Ω → ℝ) (hUm : Measurable U) (hU : Integrable U μ)
    (G G' : MeasurableSpace Ω) (hG : G ≤ mΩ) (hG' : G' ≤ mΩ)
    (hInd : Indep (MeasurableSpace.comap U inferInstance ⊔ G) G' μ) :
    μ[U | G ⊔ G'] =ᵐ[μ] μ[U | G] := by
  have hUD : Measurable[MeasurableSpace.comap U inferInstance ⊔ G] U :=
    Measurable.of_comap_le le_sup_left
  exact iidSource_condExp_enlargement (MeasurableSpace.comap U inferInstance ⊔ G) G G'
    (sup_le hUm.comap_le hG) le_sup_right hG' hInd U hU hUD.stronglyMeasurable

/-- Lines 2542–2544: the hypotheses of `*` hold with `U = Z_k` (`k ≤ n`),
`G = σ(S_n)`, `G' = σ(Z_{n+1}, Z_{n+2}, …)`, and `F_n = σ(G ∪ G')`; hence
`E(Z_k | F_n) = E(Z_k | S_n)`. -/
theorem source_empirical_enlargement_instance
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (n k : ℕ) (hk : k < n+1) :
    iidSourceEmpiricalSigma Z n =
        MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance ⊔ iidSourceFutureSigma Z n ∧
      Indep (MeasurableSpace.comap (Z k) inferInstance ⊔
        MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance) (iidSourceFutureSigma Z n) μ ∧
      μ[Z k | iidSourceEmpiricalSigma Z n] =ᵐ[μ]
        μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] := by
  have hpast := iidSource_past_future_independent Z hm hi n
  have hle : MeasurableSpace.comap (Z k) inferInstance ⊔
      MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance ≤ iidSourcePastSigma Z n :=
    sup_le (iidSourcePastSigma_coordinate Z n k hk).comap_le
      (iidSourceBlockSum_past_measurable Z n).comap_le
  have hInd : Indep (MeasurableSpace.comap (Z k) inferInstance ⊔
      MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance) (iidSourceFutureSigma Z n) μ :=
    indep_of_indep_of_le_left hpast hle
  refine ⟨rfl, hInd, ?_⟩
  exact source_condExp_enlargement (Z k) (hm k) (hint k) _ _
    (Finset.measurable_sum _ fun j _ => hm j).comap_le
    (iSup_le fun j => iSup_le fun _ => (hm j).comap_le) hInd

/-! ### The exchangeability property `**` (lines 2545–2548) -/

/-- Lines 2545–2548, exchangeability: the law of `(Z_1,…,Z_n)` is invariant under
permutation of the indices, so the joint law of `(Z_k, S_n)` does not depend on `k`. -/
theorem source_empirical_exchangeable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    (∀ e : Equiv.Perm (Fin (n+1)),
      IdentDistrib (fun ω (i : Fin (n+1)) => Z i ω) (fun ω i => Z (e i) ω) μ μ) ∧
    ∀ i j : Fin (n+1), IdentDistrib (fun ω => (Z i ω, ∑ k : Fin (n+1), Z k ω))
      (fun ω => (Z j ω, ∑ k : Fin (n+1), Z k ω)) μ μ :=
  ⟨fun e => iidSource_finite_exchangeability (fun i : Fin (n+1) => Z i) (fun i => hm i)
      (hi.precomp Fin.val_injective) (fun i j => heq i j) e,
   fun i j => iidSource_summand_sum_identDistrib (fun i : Fin (n+1) => Z i) (fun i => hm i)
      (hi.precomp Fin.val_injective) (fun i j => heq i j) i j⟩

/-- Lines 2545–2548: `E(Z_k | S_n) = h_k(S_n)` with `h_k` measurable, and
`h_k(s) = E(Z_k | S_n = s)` does not depend on `k`: any two such factorisations
agree almost everywhere for the law of `S_n` (the only sense in which a
conditional expectation given `S_n = s` is defined). A common choice is
`h(s) = s/n`. -/
theorem source_empirical_conditional_factor
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    (∀ k, k < n+1 →
      μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
        (fun s : ℝ => s / (n+1 : ℕ)) ∘ iidSourceBlockSum Z n) ∧
    ∀ k j (h_k h_j : ℝ → ℝ), k < n+1 → j < n+1 → Measurable h_k → Measurable h_j →
      μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
        h_k ∘ iidSourceBlockSum Z n →
      μ[Z j | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
        h_j ∘ iidSourceBlockSum Z n →
      h_k =ᵐ[μ.map (iidSourceBlockSum Z n)] h_j := by
  have hcommon : ∀ k, k < n+1 →
      μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
        (fun s : ℝ => s / (n+1 : ℕ)) ∘ iidSourceBlockSum Z n := fun k hk =>
    (iidSource_simple_condExp_summand Z hm hint hi heq n k hk).trans
      (iidSource_simple_condExp_mean Z hm hint hi heq n)
  refine ⟨hcommon, ?_⟩
  intro k j hk' hj' hk hj hmk hmj hfk hfj
  have hS : Measurable (iidSourceBlockSum Z n) := Finset.measurable_sum _ fun i _ => hm i
  rw [Filter.EventuallyEq, ae_map_iff hS.aemeasurable (measurableSet_eq_fun hmk hmj)]
  filter_upwards [hfk, hfj, iidSource_simple_condExp_summand Z hm hint hi heq n k hk,
    iidSource_simple_condExp_summand Z hm hint hi heq n j hj] with ω h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2
  rw [← h1, ← h2, h3, h4]

/-! ### The display of lines 2517–2525 and its consequences -/

/-- Lines 2517–2525, each equality of the display (a.s.), for `S_n` and the
decreasing σ-algebra `F_n = σ(S_n, Z_{n+1}, …)`:
`S_n = E(S_n|F_n) = Σ_k E(Z_k|F_n) = Σ_k E(Z_k|S_n) = n E(Z_1|S_n) = n E(X_1|S_n) = n E(X_1|F_n)`. -/
theorem source_empirical_display
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    let F := iidSourceEmpiricalSigma Z n
    let Gs := MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance
    iidSourceBlockSum Z n = μ[iidSourceBlockSum Z n | F] ∧
    μ[iidSourceBlockSum Z n | F] =ᵐ[μ] ∑ k ∈ Finset.range (n+1), μ[Z k | F] ∧
    (∑ k ∈ Finset.range (n+1), μ[Z k | F]) =ᵐ[μ] ∑ k ∈ Finset.range (n+1), μ[Z k | Gs] ∧
    (∑ k ∈ Finset.range (n+1), μ[Z k | Gs]) =ᵐ[μ] ((n+1 : ℕ) : ℝ) • μ[Z 0 | Gs] ∧
    iidSourceMean Z 0 = Z 0 ∧
    μ[iidSourceMean Z 0 | Gs] =ᵐ[μ] μ[iidSourceMean Z 0 | F] := by
  intro F Gs
  have hF : F ≤ mΩ := iidSourceEmpiricalSigma_le Z hm n
  have hSint : Integrable (iidSourceBlockSum Z n) μ := integrable_finsetSum _ fun k _ => hint k
  have hmean0 : iidSourceMean Z 0 = Z 0 := by
    funext ω; simp [iidSourceMean, iidSourceBlockSum]
  refine ⟨(condExp_of_stronglyMeasurable hF
      (iidSourceEmpiricalSigma_blockSum_measurable Z n).stronglyMeasurable hSint).symm, ?_, ?_, ?_,
    hmean0, ?_⟩
  · have hsum := condExp_finsetSum (μ := μ) (s := Finset.range (n+1)) (fun k _ => hint k) F
    have he : (∑ k ∈ Finset.range (n+1), Z k) = iidSourceBlockSum Z n := by
      funext ω; simp [iidSourceBlockSum]
    rwa [he] at hsum
  · have hall : ∀ᵐ ω ∂μ, ∀ k, k < n+1 → μ[Z k | F] ω = μ[Z k | Gs] ω := by
      apply ae_all_iff.mpr; intro k
      by_cases hk : k < n+1
      · exact ((source_empirical_enlargement_instance Z hm hint hi n k hk).2.2).mono
          fun ω h _ => h
      · exact ae_of_all μ fun _ h => (hk h).elim
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k hk => hω k (Finset.mem_range.mp hk)
  · have hall : ∀ᵐ ω ∂μ, ∀ k, k < n+1 → μ[Z k | Gs] ω = μ[Z 0 | Gs] ω := by
      apply ae_all_iff.mpr; intro k
      by_cases hk : k < n+1
      · exact (iidSource_simple_condExp_summand Z hm hint hi heq n k hk).mono fun ω h _ => h
      · exact ae_of_all μ fun _ h => (hk h).elim
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k hk => hω k (Finset.mem_range.mp hk)]
    simp
  · rw [hmean0]
    exact ((source_empirical_enlargement_instance Z hm hint hi n 0 (by omega)).2.2).symm

/-- Line 2517–2549 (refined target): for `1 ≤ k ≤ n`,
`E(Z_k | S_n, Z_{n+1}, …) = E(Z_k | S_n) = S_n / n`. -/
theorem source_empirical_individual_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n k : ℕ) (hk : k < n+1) :
    μ[Z k | iidSourceEmpiricalSigma Z n] =ᵐ[μ]
        μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] ∧
      μ[Z k | MeasurableSpace.comap (iidSourceBlockSum Z n) inferInstance] =ᵐ[μ]
        iidSourceMean Z n :=
  ⟨(source_empirical_enlargement_instance Z hm hint hi n k hk).2.2,
   (iidSource_simple_condExp_summand Z hm hint hi heq n k hk).trans
      (iidSource_simple_condExp_mean Z hm hint hi heq n)⟩

/-- Line 2526: `X_n = S_n/n = E(X_1 | F_n)` for every `n`. -/
theorem source_empirical_mean_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    μ[iidSourceMean Z 0 | iidSourceEmpiricalSigma Z n] =ᵐ[μ] iidSourceMean Z n := by
  have hmean0 : iidSourceMean Z 0 = Z 0 := by
    funext ω; simp [iidSourceMean, iidSourceBlockSum]
  rw [hmean0]
  exact iidSource_empirical_condExp_representation Z hm hint hi heq n

/-- Lines 2527–2531: since `F_n ⊇ F_{n+1}`,
`E(X_n|F_{n+1}) = E(E(X_1|F_n)|F_{n+1}) = E(X_1|F_{n+1}) = X_{n+1}`. -/
theorem source_empirical_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) :
    iidSourceEmpiricalSigma Z (n+1) ≤ iidSourceEmpiricalSigma Z n ∧
    μ[iidSourceMean Z n | iidSourceEmpiricalSigma Z (n+1)] =ᵐ[μ]
      μ[μ[iidSourceMean Z 0 | iidSourceEmpiricalSigma Z n] | iidSourceEmpiricalSigma Z (n+1)] ∧
    μ[μ[iidSourceMean Z 0 | iidSourceEmpiricalSigma Z n] | iidSourceEmpiricalSigma Z (n+1)] =ᵐ[μ]
      μ[iidSourceMean Z 0 | iidSourceEmpiricalSigma Z (n+1)] ∧
    μ[iidSourceMean Z 0 | iidSourceEmpiricalSigma Z (n+1)] =ᵐ[μ] iidSourceMean Z (n+1) := by
  have hdec := iidSourceEmpiricalSigma_decreasing Z (Nat.le_succ n)
  exact ⟨hdec, condExp_congr_ae (source_empirical_mean_condExp Z hm hint hi heq n).symm,
    condExp_condExp_of_le hdec (iidSourceEmpiricalSigma_le Z hm n),
    source_empirical_mean_condExp Z hm hint hi heq (n+1)⟩

/-! ### Source indexing with `X_0 = X_1`, `F_0 = F_1` (lines 2532–2534) -/

/-- Source `X_n = S_n/n` for `n ≥ 1`, and `X_0 = X_1`. -/
def sourceEmpiricalX {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : Ω → ℝ := iidSourceMean Z (n-1)

/-- Source `F_n = σ(S_n, Z_{n+1}, …)` for `n ≥ 1`, and `F_0 = F_1`. -/
@[instance_reducible] def sourceEmpiricalF {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) : MeasurableSpace Ω :=
  iidSourceEmpiricalSigma Z (n-1)

theorem sourceEmpiricalX_spec {Ω : Type*} (Z : ℕ→Ω→ℝ) (n : ℕ) (hn : 1 ≤ n) (ω : Ω) :
    sourceEmpiricalX Z n ω = (∑ k ∈ Finset.range n, Z k ω) / n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  simp [sourceEmpiricalX, iidSourceMean, iidSourceBlockSum]

/-- Lines 2532–2534: with `X_0 = X_1` and `F_0 = F_1`, `(X_n)_{n∈ℕ}` is a
reversed martingale for the iid integrable sequence. -/
theorem source_empirical_reversed_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    sourceEmpiricalX Z 0 = sourceEmpiricalX Z 1 ∧ sourceEmpiricalF Z 0 = sourceEmpiricalF Z 1 ∧
      SourceReverseMartingale (sourceEmpiricalF Z) (sourceEmpiricalX Z) μ := by
  have hr := iidSource_empirical_reverseMartingale Z hm hint hi heq
  refine ⟨rfl, rfl, ⟨fun i j hij => hr.decreasing (Nat.sub_le_sub_right hij 1),
    fun n => hr.le_ambient _, fun n => hr.measurable _, fun n => hr.integrable _, ?_⟩⟩
  intro n
  cases n with
  | zero =>
    exact Filter.Eventually.of_forall (congrFun
      (condExp_of_stronglyMeasurable (hr.le_ambient 0) (hr.measurable 0) (hr.integrable 0)))
  | succ n => exact hr.step n

end
end ProSto.Martingales
