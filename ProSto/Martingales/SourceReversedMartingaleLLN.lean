import ProSto.Martingales.IIDStrongLawReverseSourceTheorem
import ProSto.Martingales.SourceReversedMartingaleConvergence

/-! ch-martingales.tex lines 2595–2677: the iid strong law of large numbers as a
corollary of reversed-martingale convergence, its proof (with the Kolmogorov
zero-one footnote and the Borel zero-one law), the refinement
`X_∞ = E(X_n | F_∞)`, and the closing remark on the sources of a.s. convergence.

Indexing: Lean `Z k` is the source `Z_{k+1}`; `iidSourceMean Z n = S_{n+1}/(n+1)`. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal
namespace ProSto.Martingales
noncomputable section

/-- Corollary (lines 2595–2601): if `(Z_n)_{n≥1}` is iid integrable then
`(Z_1+⋯+Z_n)/n → E(Z_1)` a.s. and in `L¹`, obtained from the reversed
martingale of Example `marenviid`. (Lean summation over `Z_0,…,Z_{n-1}`; the
value at `n = 0` is irrelevant for limits.) -/
theorem source_iid_lln_reversed
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hi : iIndepFun Z μ)
    (heq : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hInt : Integrable (Z 0) μ) :
    (∀ᵐ ω ∂μ, Tendsto (fun n => (∑ k ∈ Finset.range n, Z k ω) / (n:ℝ)) atTop
      (𝓝 (∫ ω, Z 0 ω ∂μ))) ∧
    Tendsto (fun n => eLpNorm ((fun ω => (∑ k ∈ Finset.range n, Z k ω) / (n:ℝ)) -
      fun _ => ∫ ω, Z 0 ω ∂μ) 1 μ) atTop (𝓝 0) :=
  iidStrongLaw_reverse_source Z hm hi heq hInt

/-- A real variable measurable for a σ-algebra independent of itself (such as the
tail σ-algebra of independent variables) and integrable is a.s. constant. -/
theorem source_selfIndep_ae_const
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (T : MeasurableSpace Ω) (hT : T ≤ mΩ) (hInd : Indep T T μ)
    (Y : Ω → ℝ) (hY : Measurable[T] Y) (hYi : Integrable Y μ) :
    Y =ᵐ[μ] fun _ => ∫ ω, Y ω ∂μ := by
  have hself : μ[Y|T] = Y := condExp_of_stronglyMeasurable hT hY.stronglyMeasurable hYi
  have hc := condExp_indep_eq hT hT hY.stronglyMeasurable hInd
  rwa [hself] at hc

/-- The proof of the corollary (lines 2605–2629; refined target
`tail-zeroone-SLLN-limit-version`): the reversed martingale gives `X_∞ ∈ L¹` with
`S_n/n → X_∞` a.s. and in `L¹`; `E(Z_1) = E(S_n/n) → E(X_∞)`; the limit
`X_∞ = lim S_n/n` has a version measurable for `σ(Z_{n+1}, Z_{n+2}, …)` for
every `n` (removing the first terms), hence for the tail σ-algebra; tail
events have probability `0` or `1` (Kolmogorov), tail events are independent of
themselves, and `X_∞` is a.s. constant, equal to `E(Z_1)`. -/
theorem source_iid_lln_proof
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : ℕ→Ω→ℝ) (hm : ∀ k, Measurable (Z k)) (hint : ∀ k, Integrable (Z k) μ)
    (hi : iIndepFun Z μ) (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => iidSourceMean Z n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (iidSourceMean Z n - L) 1 μ) atTop (𝓝 0)) ∧
    (∀ n, (∫ ω, iidSourceMean Z n ω ∂μ) = ∫ ω, Z 0 ω ∂μ) ∧
    (∀ m (ω : Ω), Tendsto (fun n => iidSourceMean Z n ω - iidSourceTailMean Z m n ω) atTop (𝓝 0)) ∧
    (∀ m, Measurable[iidSourceTailCutSigma Z m] (iidSourceEmpiricalLimit Z)) ∧
    Measurable[iidSourceTailSigma Z] (iidSourceEmpiricalLimit Z) ∧
    (∀ t, MeasurableSet[iidSourceTailSigma Z] t → μ t = 0 ∨ μ t = 1) ∧
    Indep (iidSourceTailSigma Z) (iidSourceTailSigma Z) μ ∧
    ∀ L : Ω → ℝ, Integrable L μ →
      (∀ᵐ ω ∂μ, Tendsto (fun n => iidSourceMean Z n ω) atTop (𝓝 (L ω))) →
      Tendsto (fun n => ∫ ω, iidSourceMean Z n ω ∂μ) atTop (𝓝 (∫ ω, L ω ∂μ)) ∧
      iidSourceEmpiricalLimit Z =ᵐ[μ] L ∧ L =ᵐ[μ] fun _ => ∫ ω, Z 0 ω ∂μ := by
  have hr := iidSource_empirical_reverseMartingale Z hm hint hi heq
  have hTailMeas := iidSourceEmpiricalLimit_tail_measurable Z
  have hTailLe : iidSourceTailSigma Z ≤ mΩ :=
    limsup_le_iSup.trans (iSup_le fun k => (hm k).comap_le)
  have hMean (n : ℕ) : (∫ ω, iidSourceMean Z n ω ∂μ) = ∫ ω, Z 0 ω ∂μ :=
    (integral_congr_ae (iidSource_empirical_condExp_representation Z hm hint hi heq n)).symm.trans
      (integral_condExp (iidSourceEmpiricalSigma_le Z hm n))
  have hcut (m : ℕ) : iidSourceTailSigma Z ≤ iidSourceTailCutSigma Z m := by
    unfold iidSourceTailSigma
    rw [limsup_eq_iInf_iSup_of_nat]
    exact iInf_le _ m
  refine ⟨source_reversed_martingale_convergence hr, hMean, iidSource_remove_prefix Z,
    fun m => hTailMeas.mono (hcut m) le_rfl, hTailMeas,
    fun t ht => measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun n => (hm n).comap_le) hi ht,
    iidSourceTailSigma_independent_self Z hm hi, ?_⟩
  intro L hL hAE
  have hUI : Tendsto (fun n => eLpNorm (iidSourceMean Z n - L) 1 μ) atTop (𝓝 0) :=
    (source_reversed_fatou_ui_L1 hr).2.2.2 L hL hAE
  have hIntConv := tendsto_integral_of_L1' L
    (Filter.Eventually.of_forall (iidSourceMean_integrable Z hint)) hUI
  have hTailEq : iidSourceEmpiricalLimit Z =ᵐ[μ] L := by
    filter_upwards [hAE] with ω hω
    change (liminf (fun n => (iidSourceMean Z n ω : EReal)) atTop).toReal = L ω
    rw [(EReal.tendsto_coe.mpr hω).liminf_eq]
    exact EReal.toReal_coe _
  refine ⟨hIntConv, hTailEq, ?_⟩
  have hTailInt : Integrable (iidSourceEmpiricalLimit Z) μ := hL.congr hTailEq.symm
  have hc := source_selfIndep_ae_const _ hTailLe (iidSourceTailSigma_independent_self Z hm hi)
    _ hTailMeas hTailInt
  have hInitial : (∫ ω, L ω ∂μ) = ∫ ω, Z 0 ω ∂μ := by
    apply tendsto_nhds_unique hIntConv
    simpa only [hMean] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ∫ ω, Z 0 ω ∂μ) atTop (𝓝 (∫ ω, Z 0 ω ∂μ)))
  rw [integral_congr_ae hTailEq, hInitial] at hc
  exact hTailEq.symm.trans hc

/-- Footnote (lines 2614–2631): Kolmogorov's zero-one law. If `(G_n)` are
independent sub-σ-algebras, every event of the tail σ-algebra
`limsup G_n = ⋂_n σ(⋃_{m≥n} G_m)` has probability `0` or `1`, and the tail
σ-algebra is independent of itself. -/
theorem source_kolmogorov_zero_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Gs : ℕ → MeasurableSpace Ω) (hle : ∀ n, Gs n ≤ mΩ) (hind : iIndep Gs μ) :
    limsup Gs atTop = ⨅ n, ⨆ m ≥ n, Gs m ∧
    (∀ t, MeasurableSet[limsup Gs atTop] t → μ t = 0 ∨ μ t = 1) ∧
    Indep (limsup Gs atTop) (limsup Gs atTop) μ :=
  ⟨limsup_eq_iInf_iSup_of_nat, fun _ ht => measure_zero_or_one_of_measurableSet_limsup_atTop hle hind ht,
    indep_limsup_atTop_self hle hind⟩

/-- Footnote (lines 2623–2631; refined target `Borel-zeroone-from-tail`): if
`(A_n)` are independent events, `limsup A_n` belongs to the tail σ-algebra of
`G_n = σ(A_n) = {∅, A_n, A_nᶜ, Ω}`, hence `P(limsup A_n) ∈ {0,1}`. -/
theorem source_borel_zero_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hind : iIndepSet A μ) :
    (∀ n t, MeasurableSet[MeasurableSpace.generateFrom {A n}] t ↔ t ∈ ({∅, A n, (A n)ᶜ, Set.univ} : Set (Set Ω))) ∧
    MeasurableSet[limsup (fun n => MeasurableSpace.generateFrom {A n}) atTop] (limsup A atTop) ∧
    (μ (limsup A atTop) = 0 ∨ μ (limsup A atTop) = 1) := by
  have hTail : MeasurableSet[limsup (fun n => MeasurableSpace.generateFrom {A n}) atTop]
      (limsup A atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
    intro N
    rw [← Filter.limsup_nat_add A N, limsup_eq_iInf_iSup_of_nat]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => ?_
    have h1 : MeasurableSet[MeasurableSpace.generateFrom {A (i+N)}] (A (i+N)) :=
      MeasurableSpace.measurableSet_generateFrom rfl
    exact (le_iSup₂ (f := fun m (_ : m ≥ N) => MeasurableSpace.generateFrom {A m}) (i+N)
      (by omega)) _ h1
  refine ⟨fun n t => ?_, hTail, ?_⟩
  · rw [measurableSet_generateFrom_singleton_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  · exact measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun n => MeasurableSpace.generateFrom_le fun t ht => by
        rw [Set.mem_singleton_iff.mp ht]; exact hA n)
      ((iIndepSet_iff_iIndep A μ).mp hind) hTail

/-- Refinement (lines 2650–2652; refined target
`reverse-convergence-terminal-intersection`): for a reversed martingale with
a.s. limit `X_∞`, `X_∞ = E(X_n | F_∞)` a.s. for every `n`, where
`F_∞ = ⋂_n F_n`. -/
theorem source_reversed_limit_condExp_terminal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ} (hX : SourceReverseMartingale G X μ)
    (L : Ω → ℝ) (hL : Integrable L μ)
    (hAE : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) (n : ℕ) :
    μ[X n | ⨅ k, G k] =ᵐ[μ] L := by
  set Gi := ⨅ k, G k with hGi
  have hGile : Gi ≤ mΩ := (iInf_le G 0).trans (hX.le_ambient 0)
  -- a version of the limit measurable for every `G k`, hence for `Gi`
  let L' : Ω → ℝ := fun ω => liminf (fun m => X m ω) atTop
  have hL'k (k : ℕ) : Measurable[G k] L' := by
    have he : L' = fun ω => liminf (fun m => X (m+k) ω) atTop := by
      funext ω; exact (Filter.liminf_nat_add (fun m => X m ω) k).symm
    rw [he]
    exact Measurable.liminf fun m =>
      ((hX.measurable (m+k)).mono (hX.decreasing (Nat.le_add_left k m))).measurable
  have hL' : Measurable[Gi] L' := fun s hs =>
    MeasurableSpace.measurableSet_iInf.mpr fun k => hL'k k hs
  have hLL' : L =ᵐ[μ] L' := by
    filter_upwards [hAE] with ω hω
    exact hω.liminf_eq.symm
  have hL'int : Integrable L' μ := hL.congr hLL'
  have hcL : μ[L | Gi] =ᵐ[μ] L := by
    have h1 : μ[L | Gi] =ᵐ[μ] μ[L' | Gi] := condExp_congr_ae hLL'
    rw [condExp_of_stronglyMeasurable hGile hL'.stronglyMeasurable hL'int] at h1
    exact h1.trans hLL'.symm
  have hstep (m : ℕ) (hm : n ≤ m) : μ[X n | Gi] =ᵐ[μ] μ[X m | Gi] :=
    (condExp_condExp_of_le (iInf_le G m) (hX.le_ambient m)).symm.trans
      (condExp_congr_ae (hX.conditional_iterate hm))
  have hL1 := (source_reversed_fatou_ui_L1 hX).2.2.2 L hL hAE
  have hbound (m : ℕ) (hm : n ≤ m) :
      eLpNorm (μ[X n | Gi] - μ[L | Gi]) 1 μ ≤ eLpNorm (X m - L) 1 μ := by
    have hsub : μ[X m - L | Gi] =ᵐ[μ] μ[X m | Gi] - μ[L | Gi] :=
      condExp_sub (hX.integrable m) hL Gi
    calc eLpNorm (μ[X n | Gi] - μ[L | Gi]) 1 μ
        = eLpNorm (μ[X m - L | Gi]) 1 μ := by
          apply eLpNorm_congr_ae
          filter_upwards [hstep m hm, hsub] with ω h1 h2
          simp only [Pi.sub_apply] at h2 ⊢
          rw [h1, h2]
      _ ≤ eLpNorm (X m - L) 1 μ := eLpNorm_condExp_le_eLpNorm _ le_rfl
  have hzero : eLpNorm (μ[X n | Gi] - μ[L | Gi]) 1 μ = 0 := by
    apply le_antisymm _ bot_le
    exact ge_of_tendsto hL1 (eventually_atTop.mpr ⟨n, fun m hm => hbound m hm⟩)
  rw [eLpNorm_eq_zero_iff one_ne_zero] at hzero
  have hdiff : μ[X n | Gi] =ᵐ[μ] μ[L | Gi] := by
    filter_upwards [hzero] with ω hω
    simpa [sub_eq_zero] using hω
  exact hdiff.trans hcL

/-- Lines 2672–2677: for `X` with values in `[0,∞]`, `E(X) < ∞` implies
`X < ∞` a.s. and `E(X) = 0` implies `X = 0` a.s. -/
theorem source_extended_nonneg_finite_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable X μ) :
    ((∫⁻ ω, X ω ∂μ) < ∞ → ∀ᵐ ω ∂μ, X ω < ∞) ∧
    ((∫⁻ ω, X ω ∂μ) = 0 → X =ᵐ[μ] 0) :=
  ⟨fun h => ae_lt_top' hX h.ne, fun h => (lintegral_eq_zero_iff' hX).mp h⟩

end
end ProSto.Martingales
