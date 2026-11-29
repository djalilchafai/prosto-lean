import ProSto.Martingales.MartingaleCltFullSourceTheorem

/-! Source-faithful endpoints for the opening reductions of the active proof of
`tlcmart` (ch-martingales.tex lines 2930–3003): removal of the initial value,
the notation `X_{n,k}, S_{n,k}, v_{n,k}, V_{n,k}, L_n(ε)`, the statement of
`tlcm-trunc` (a)/(b) and the steps of its proof.

Indexing convention (shared with the accepted modules): the source index
`k = 1,…,n` is represented by `k = 0,…,n-1`; thus the source `X_{n,k}` is
`martingaleCltNormalizedIncrement M σ n (k-1)`, conditioned on `ℱ (k-1)`.
Prefix sums `martingaleCltPrefix f k = ∑_{j<k} f j` give `S_{n,k}`, `V_{n,k}`. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

/-! ### Removal of the initial value (lines 2931–2934) -/

/-- `M - M_0` is a square-integrable martingale with the same increments and
hence the same oblique bracket as `M`; `M_0/σ_n → 0` in `L²`; and removing
`M_0` does not change the weak limit (in both directions). -/
theorem source_clt_initial_term_removal
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hσ : Tendsto σ atTop atTop) :
    Martingale (fun n ω => M n ω - M 0 ω) ℱ P ∧
    (∀ n, MemLp (fun ω => M n ω - M 0 ω) 2 P) ∧
    (∀ k ω, (M (k+1) ω - M 0 ω) - (M k ω - M 0 ω) = M (k+1) ω - M k ω) ∧
    (∀ n, obliqueBracket ℱ P (fun n ω => M n ω - M 0 ω) n = obliqueBracket ℱ P M n) ∧
    Tendsto (fun n => eLpNorm (fun ω => M 0 ω / σ n) 2 P) atTop (𝓝 0) ∧
    (TendstoInDistribution (fun n ω => (M n ω - M 0 ω)/σ n) atTop id (fun _ => P)
        (gaussianReal 0 1) ↔
      TendstoInDistribution (fun n ω => M n ω/σ n) atTop id (fun _ => P)
        (gaussianReal 0 1)) := by
  have hc : Martingale (fun _ => M 0) ℱ P :=
    martingale_const_fun ℱ P (hM.stronglyMeasurable 0) (hM.integrable 0)
  have hsub := hM.sub hc
  have hL := martingaleClt_initial_value_L2_tendsto P (M 0) (hL2 0) σ hσ
  refine ⟨hsub, fun n => (hL2 n).sub (hL2 0), fun k ω => by ring, fun n => ?_, hL, ?_, ?_⟩
  · unfold obliqueBracket obliqueBracketIncrement
    congr 1
    funext k
    congr 1
    funext ω
    ring
  · exact martingaleClt_initial_value_distribution_reduction P ℱ M hM hL2 σ hσ
  · intro h
    have hp : TendstoInMeasure P (fun n ω => (-M 0 ω)/σ n) atTop (0 : Ω → ℝ) := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using
        martingaleClt_initial_value_L2_tendsto P (fun ω => -M 0 ω) (hL2 0).neg σ hσ
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ id h
    · have he : ((fun n ω => (M n ω - M 0 ω)/σ n) - fun n ω => M n ω/σ n) =
          fun n ω => (-M 0 ω)/σ n := by
        funext n ω
        simp only [Pi.sub_apply]
        ring
      rw [he]
      exact hp
    · intro n
      exact ((((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable.sub
        ((hM.stronglyMeasurable 0).mono (ℱ.le 0)).measurable).div_const _).aemeasurable

/-! ### Notation (lines 2936–2949) -/

/-- The source tail indicator convention: `x² 1_{|x|>ε}`. -/
theorem source_clt_tailSquare_eq (ε x : ℝ) :
    martingaleCltTailSquare ε x = x^2 * ({y : ℝ | ε < |y|}.indicator (fun _ => (1:ℝ)) x) := by
  unfold martingaleCltTailSquare
  by_cases h : ε < |x|
  · simp [h]
  · simp [h]

/-- `X_{n,k}=ΔM_k/σ_n`, `S_{n,k}=∑_{j≤k}X_{n,j}`, `v_{n,k}=E(X_{n,k}²|F_{k-1})`,
`V_{n,k}=∑_{j≤k}v_{n,j}`, `S_{n,0}=V_{n,0}=0`, `S_n=S_{n,n}=(M_n-M_0)/σ_n`,
`V_n=V_{n,n}` and `L_n(ε)=∑_k E(X_{n,k}² 1_{|X_{n,k}|>ε}|F_{k-1})`
(shifted index `k ↦ k-1`). -/

theorem source_clt_array_notation (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ)
    (n k : ℕ) (ε : ℝ) :
    let X := martingaleCltNormalizedIncrement M σ
    (X n k = fun ω => (M (k+1) ω - M k ω)/σ n) ∧
    (∀ ω, martingaleCltPrefix (fun j => X n j ω) k = ∑ j ∈ Finset.range k, X n j ω) ∧
    (martingaleCltConditionalVariance P ℱ (X n) k = P[(fun ω => (X n k ω)^2) | ℱ k]) ∧
    (∀ ω, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ (X n) j ω) k =
      ∑ j ∈ Finset.range k, martingaleCltConditionalVariance P ℱ (X n) j ω) ∧
    (∀ ω, martingaleCltPrefix (fun j => X n j ω) 0 = 0 ∧
      martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ (X n) j ω) 0 = 0) ∧
    (∀ ω, martingaleCltPrefix (fun j => X n j ω) n = (M n ω - M 0 ω)/σ n) ∧
    (∀ ω, martingaleCltArrayVariance P (fun _ => ℱ) X n ω =
      martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ (X n) j ω) n) ∧
    (∀ ω, martingaleCltArrayLindeberg P (fun _ => ℱ) X ε n ω =
      ∑ j ∈ Finset.range n, P[(fun z => (X n j z)^2 *
        ({y : ℝ | ε < |y|}.indicator (fun _ => (1:ℝ)) (X n j z))) | ℱ j] ω) := by
  intro X
  refine ⟨rfl, fun ω => rfl, rfl, fun ω => rfl, fun ω => ⟨by simp [martingaleCltPrefix],
    by simp [martingaleCltPrefix]⟩, fun ω => martingaleCltNormalized_sum M σ n ω,
    fun ω => rfl, fun ω => ?_⟩
  simp only [martingaleCltArrayLindeberg, martingaleCltPrefix, martingaleCltConditionalTail]
  congr 1
  funext j
  congr 2
  funext z
  exact source_clt_tailSquare_eq ε _

/-! ### Reformulation of (i) and (ii) (lines 2974–2975) -/

/-- (i) is `V_n → 1` and (ii) is `L_n(ε) → 0` in probability for the array. -/

theorem source_clt_hypotheses_reformulation (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n) :
    (TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω/(σ n)^2) atTop (fun _ => 1) ↔
      TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ)
        (martingaleCltNormalizedIncrement M σ)) atTop (fun _ => 1)) ∧
    ∀ ε : ℝ, (TendstoInMeasure P (martingaleCltOriginalLindeberg P ℱ M σ ε) atTop (0 : Ω → ℝ) ↔
      TendstoInMeasure P (martingaleCltArrayLindeberg P (fun _ => ℱ)
        (martingaleCltNormalizedIncrement M σ) ε) atTop (0 : Ω → ℝ)) := by
  refine ⟨⟨fun h => h.congr (fun n => (martingaleCltNormalized_total_variance P ℱ M σ n).symm) .rfl,
    fun h => h.congr (fun n => martingaleCltNormalized_total_variance P ℱ M σ n) .rfl⟩,
    fun ε => ⟨fun h => h.congr
      (fun n => (martingaleCltNormalized_lindeberg P ℱ M σ n (hs n) ε).symm) .rfl,
    fun h => h.congr (fun n => martingaleCltNormalized_lindeberg P ℱ M σ n (hs n) ε) .rfl⟩⟩

/-! ### Statement of `tlcm-trunc` (a) (lines 2953–2964) -/

/-- Part (a): it suffices to prove the CLT for row sums of martingale
difference arrays satisfying the alternative hypothesis (`V_n → 1` in
probability, `0 ≤ V_n ≤ C` a.s. for a constant `C`, `E(L_n(ε)) → 0`). The
alternative is quantified over arrays adapted to the original filtration,
the class containing the localized array used in the source proof. -/
theorem source_tlcm_trunc_a_sufficiency
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω/(σ n)^2)
      atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ))
    (H : ∀ (Y : ℕ → ℕ → Ω → ℝ) (C : ℝ),
      (∀ n k, StronglyMeasurable[ℱ (k+1)] (Y n k)) → (∀ n k, MemLp (Y n k) 2 P) →
      (∀ n k, P[Y n k | ℱ k] =ᵐ[P] 0) →
      TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ) Y) atTop (fun _ => 1) →
      (∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ∧
        martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ≤ C) →
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n => ∫ ω, martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ∂P) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => martingaleCltPrefix (fun k => Y n k ω) n)
        atTop id (fun _ => P) (gaussianReal 0 1)) :
    TendstoInDistribution (fun n ω => M n ω/σ n) atTop id (fun _ => P) (gaussianReal 0 1) := by
  obtain ⟨hYs, hY2, hYmean, hYbound, hYvar, hYL, htransfer⟩ :=
    tlcm_trunc_localization_original_source P ℱ M hM hL2 σ hs hσ hV hL
  exact htransfer (H _ 2 hYs hY2 hYmean hYvar hYbound hYL)

/-- The CLT under the alternative hypothesis of (a) (any array of martingale
differences with one filtration per row); this is what the rest of the proof
establishes, so the sufficiency premise above is actually discharged. -/
theorem source_tlcm_trunc_a_alternative_clt
    (ℱ : ℕ → Filtration ℕ mΩ) (Y : ℕ → ℕ → Ω → ℝ) (C : ℝ)
    (hYs : ∀ n k, StronglyMeasurable[ℱ n (k+1)] (Y n k)) (hY2 : ∀ n k, MemLp (Y n k) 2 P)
    (hmean : ∀ n k, P[Y n k | ℱ n k] =ᵐ[P] 0)
    (hV : TendstoInMeasure P (martingaleCltArrayVariance P ℱ Y) atTop (fun _ => 1))
    (hb : ∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ Y n ω ∧
        martingaleCltArrayVariance P ℱ Y n ω ≤ C)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto
        (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ Y ε n ω ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => martingaleCltPrefix (fun k => Y n k ω) n)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hb 0).exists
    exact hω.1.trans hω.2
  exact martingaleClt_bounded_array_theorem P ℱ Y hYs hY2 hmean C hC
    (fun n => (hb n).mono fun _ h => h.2) hV hL

/-! ### Proof of (a): the localization (lines 2975–2991) -/

/-- `X^{(C)}_{n,k} := X_{n,k} 1_{V_{n,k} ≤ C}`: the gate is `F_{k-1}`-measurable,
hence the localized variables are again martingale differences. -/
theorem source_tlcm_trunc_localized_differences
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (C : ℝ) (n k : ℕ) :
    let X := martingaleCltNormalizedIncrement M σ
    martingaleCltLocalizationEvent P ℱ (X n) C k =
        {ω | martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ (X n) j ω) (k+1)
          ≤ C} ∧
    martingaleCltLocalizedIncrement P ℱ (X n) C k =
        (martingaleCltLocalizationEvent P ℱ (X n) C k).indicator (X n k) ∧
    MeasurableSet[ℱ k] (martingaleCltLocalizationEvent P ℱ (X n) C k) ∧
    StronglyMeasurable[ℱ (k+1)] (martingaleCltLocalizedIncrement P ℱ (X n) C k) ∧
    MemLp (martingaleCltLocalizedIncrement P ℱ (X n) C k) 2 P ∧
    P[martingaleCltLocalizedIncrement P ℱ (X n) C k | ℱ k] =ᵐ[P] 0 := by
  intro X
  exact ⟨rfl, rfl, martingaleCltLocalizationEvent_predictable P ℱ (X n) C k,
    martingaleCltLocalizedIncrement_stronglyMeasurable P ℱ (X n) C k
      (martingaleCltNormalized_stronglyMeasurable P ℱ M hM σ n k),
    martingaleCltLocalizedIncrement_memLp P ℱ (X n) C k (martingaleCltNormalized_memLp P M hL2 σ n k),
    martingaleCltLocalizedIncrement_mean_zero P ℱ (X n) C k
      ((martingaleCltNormalized_memLp P M hL2 σ n k).integrable (by norm_num))
      (martingaleCltNormalized_conditional_mean_zero P ℱ M hM σ n k)⟩

/-- The localized conditional variances are `v_{n,k} 1_{V_{n,k} ≤ C}` and their
total `V_n^{(C)}` satisfies `0 ≤ V_n^{(C)} ≤ C`. -/
theorem source_tlcm_trunc_localized_variance
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (σ : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    let X := martingaleCltNormalizedIncrement M σ
    let Y := fun n => martingaleCltLocalizedIncrement P ℱ (X n) C
    (∀ k, martingaleCltConditionalVariance P ℱ (Y n) k =ᵐ[P]
      (martingaleCltLocalizationEvent P ℱ (X n) C k).indicator
        (martingaleCltConditionalVariance P ℱ (X n) k)) ∧
    ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ∧
      martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ≤ C := by
  intro X Y
  exact ⟨fun k => martingaleCltLocalizedIncrement_variance P ℱ (X n) C k
      (martingaleCltNormalized_memLp P M hL2 σ n k),
    martingaleCltLocalizedIncrement_total_variance_bound P ℱ (X n) C hC
      (martingaleCltNormalized_memLp P M hL2 σ n) n⟩

/-- On `{V_n ≤ C}` no difference is modified, `V_n^{(C)} = V_n` and
`S_n^{(C)} = S_n`. -/
theorem source_tlcm_trunc_no_overflow
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 P)
    (σ : ℕ → ℝ) (C : ℝ) (n : ℕ) :
    let X := martingaleCltNormalizedIncrement M σ
    let Y := fun n => martingaleCltLocalizedIncrement P ℱ (X n) C
    ∀ᵐ ω ∂P, martingaleCltArrayVariance P (fun _ => ℱ) X n ω ≤ C →
      (∀ k, k < n → Y n k ω = X n k ω) ∧
      martingaleCltArrayVariance P (fun _ => ℱ) Y n ω =
        martingaleCltArrayVariance P (fun _ => ℱ) X n ω ∧
      martingaleCltPrefix (fun k => Y n k ω) n = martingaleCltPrefix (fun k => X n k ω) n := by
  intro X Y
  have hnn := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ (X n))
  filter_upwards [hnn, martingaleCltLocalizedIncrement_total_variance_agrees P ℱ (X n) C
      (martingaleCltNormalized_memLp P M hL2 σ n) n,
    martingaleCltLocalizedIncrement_sum_agrees P ℱ (X n) C n] with ω hω hvar hsum hV
  refine ⟨fun k hk => ?_, hvar hV, hsum hV⟩
  have hmem : ω ∈ martingaleCltLocalizationEvent P ℱ (X n) C k :=
    (martingaleCltPrefix_monotone _ (fun j => hω j) (show k+1 ≤ n by omega)).trans hV
  change (martingaleCltLocalizationEvent P ℱ (X n) C k).indicator (X n k) ω = X n k ω
  rw [indicator_of_mem hmem]

/-- `P(V_n > C) → 0`, `S_n^{(C)}` differs from `S_n` with probability tending
to zero, and the localized array still satisfies (i), (ii) (with Lindeberg
quantity dominated by `L_n(ε)`); finally `0 ≤ L_n^{(C)}(ε) ≤ C` and
`E(L_n^{(C)}(ε)) → 0`. Here `C > 1` is arbitrary. -/
theorem source_tlcm_trunc_localization_limits
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω/(σ n)^2)
      atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ))
    (C : ℝ) (hC : 1 < C) :
    let X := martingaleCltNormalizedIncrement M σ
    let Y := fun n => martingaleCltLocalizedIncrement P ℱ (X n) C
    Tendsto (fun n => P {ω | C < martingaleCltArrayVariance P (fun _ => ℱ) X n ω})
      atTop (𝓝 0) ∧
    Tendsto (fun n => P {ω | martingaleCltPrefix (fun k => Y n k ω) n ≠
      martingaleCltPrefix (fun k => X n k ω) n}) atTop (𝓝 0) ∧
    TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ) Y) atTop (fun _ => 1) ∧
    (∀ ε : ℝ, ∀ n, martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ≤ᵐ[P]
      martingaleCltArrayLindeberg P (fun _ => ℱ) X ε n) ∧
    (∀ ε : ℝ, 0 < ε →
      TendstoInMeasure P (martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε) atTop (0 : Ω → ℝ)) ∧
    (∀ ε : ℝ, ∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ∧
      martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ≤ C) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ∂P) atTop (𝓝 0)) := by
  intro X Y
  have hXm := martingaleCltNormalized_measurable P ℱ M hM σ
  have hX2 := martingaleCltNormalized_memLp P M hL2 σ
  have hVX : TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ) X)
      atTop (fun _ => 1) :=
    ((source_clt_hypotheses_reformulation P ℱ M σ hs).1).mp hV
  have hLX (δ : ℝ) (hδ : 0 < δ) : TendstoInMeasure P
      (martingaleCltArrayLindeberg P (fun _ => ℱ) X δ) atTop (0 : Ω → ℝ) :=
    ((source_clt_hypotheses_reformulation P ℱ M σ hs).2 δ).mp (hL δ hδ)
  obtain ⟨hYm, hY2, hYb, hYV, hYL, hch⟩ :=
    martingaleClt_localization_reduction P (fun _ => ℱ) X hXm hX2 hVX hLX C hC
  have hle (ε : ℝ) (n : ℕ) : martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ≤ᵐ[P]
      martingaleCltArrayLindeberg P (fun _ => ℱ) X ε n :=
    martingaleCltLocalizedIncrement_total_tail_le P ℱ (X n) C ε (hXm n) (hX2 n) n
  have hbd (ε : ℝ) (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ∧
      martingaleCltArrayLindeberg P (fun _ => ℱ) Y ε n ω ≤ C := by
    filter_upwards [martingaleCltArrayLindeberg_nonneg_le_variance P (fun _ => ℱ) Y hYm hY2 ε n,
      hYb n] with ω h1 h2
    exact ⟨h1.1, h1.2.trans h2.2⟩
  refine ⟨martingaleClt_overflow_probability_tendsto P _ hVX C hC, hch, hYV, hle,
    fun ε hε => ?_, hbd, hYL⟩
  apply martingaleClt_nonnegative_dominated_tendsto P _ _ (hLX ε hε)
  intro n
  filter_upwards [hbd ε n, hle ε n] with ω h1 h2
  exact ⟨h1.1, h2⟩

/-! ### Statement and proof of `tlcm-trunc` (b) (lines 2965–3000) -/

/-- `max_{1≤k≤n} v_{n,k}` (with the empty maximum `0` for `n = 0`). -/
def sourceCltMaxVariance (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range n).fold max 0 (fun k => martingaleCltConditionalVariance P (ℱ n) (X n) k ω)

theorem source_fold_max_measurable (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) (m : ℕ) :
    Measurable (fun ω => (Finset.range m).fold max 0 (fun k => f k ω)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (fun ω => (Finset.range (m+1)).fold max 0 (fun k => f k ω)) =
        fun ω => max (f m ω) ((Finset.range m).fold max 0 (fun k => f k ω)) := by
      funext ω
      rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self]
    rw [he]
    exact (hf m).max ih

theorem sourceCltMaxVariance_measurable (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) : Measurable (sourceCltMaxVariance P ℱ X n) :=
  source_fold_max_measurable _ (fun k => (stronglyMeasurable_condExp.mono ((ℱ n).le k)).measurable) n

/-- (b), first step: `v_{n,k} ≤ δ² + E(X_{n,k}² 1_{|X_{n,k}|>δ} | F_{k-1})`, hence
`max_k v_{n,k} ≤ δ² + L_n(δ)`. -/
theorem source_tlcm_trunc_b_max_bound (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (δ : ℝ) (hδ : 0 ≤ δ) (n : ℕ) :
    (∀ k, martingaleCltConditionalVariance P (ℱ n) (X n) k ≤ᵐ[P]
      fun ω => δ^2 + martingaleCltConditionalTail P (ℱ n) (X n) δ k ω) ∧
    ∀ᵐ ω ∂P, 0 ≤ sourceCltMaxVariance P ℱ X n ω ∧
      sourceCltMaxVariance P ℱ X n ω ≤ δ^2 + martingaleCltArrayLindeberg P ℱ X δ n ω := by
  have hs := martingaleCltConditionalVariance_le_small_tail P (ℱ n) (X n) (hXm n) (hX2 n) δ hδ
  refine ⟨hs, ?_⟩
  filter_upwards [ae_all_iff.mpr hs,
    ae_all_iff.mpr (martingaleCltConditionalTail_nonneg P (ℱ n) (X n) δ)] with ω hsω htω
  refine ⟨(Finset.le_fold_max _).mpr (Or.inl le_rfl), (Finset.fold_max_le _).mpr ⟨add_nonneg (sq_nonneg δ) (show (0:ℝ) ≤ ∑ j ∈ Finset.range n, martingaleCltConditionalTail P (ℱ n) (X n) δ j ω from Finset.sum_nonneg fun j _ => htω j), ?_⟩⟩
  intro k hk
  apply (hsω k).trans
  apply add_le_add le_rfl
  exact Finset.single_le_sum (f := fun j => martingaleCltConditionalTail P (ℱ n) (X n) δ j ω)
    (fun j _ => htω j) hk

/-- (b), complete argument: under `0 ≤ V_n ≤ C` and `E(L_n(ε)) → 0`,
`max_k v_{n,k} → 0` in probability, it is bounded by `C` and hence tends to `0`
in `L¹`, and `E(∑_k v_{n,k}²) ≤ C E(max_k v_{n,k}) → 0`. The clause `V_n → 1`
of the alternative is not needed for this consequence. -/
theorem source_tlcm_trunc_b (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P) (C : ℝ)
    (hb : ∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ X n ω ∧
        martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ ε : ℝ, 0 < ε → Tendsto
        (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X ε n ω ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (sourceCltMaxVariance P ℱ X) atTop (0 : Ω → ℝ) ∧
    (∀ n, ∀ᵐ ω ∂P, 0 ≤ sourceCltMaxVariance P ℱ X n ω ∧ sourceCltMaxVariance P ℱ X n ω ≤ C) ∧
    Tendsto (fun n => ∫ ω, sourceCltMaxVariance P ℱ X n ω ∂P) atTop (𝓝 0) ∧
    (∀ n, (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2 ∂P)
      ≤ C * ∫ ω, sourceCltMaxVariance P ℱ X n ω ∂P) ∧
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2 ∂P) atTop (𝓝 0) := by
  -- pathwise facts
  have hpath (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ sourceCltMaxVariance P ℱ X n ω ∧
      sourceCltMaxVariance P ℱ X n ω ≤ C ∧
      (∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2) ≤
        C * sourceCltMaxVariance P ℱ X n ω := by
    filter_upwards [hb n, ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P (ℱ n) (X n))]
      with ω hω hv
    set m := sourceCltMaxVariance P ℱ X n ω with hm
    have hm0 : 0 ≤ m := (Finset.le_fold_max _).mpr (Or.inl le_rfl)
    have hkm (k : ℕ) (hk : k ∈ Finset.range n) :
        martingaleCltConditionalVariance P (ℱ n) (X n) k ω ≤ m :=
      (Finset.le_fold_max _).mpr (Or.inr ⟨k, hk, le_rfl⟩)
    have hmV : m ≤ martingaleCltArrayVariance P ℱ X n ω := by
      apply (Finset.fold_max_le _).mpr ⟨hω.1, fun k hk => ?_⟩
      exact Finset.single_le_sum (f := fun j => martingaleCltConditionalVariance P (ℱ n) (X n) j ω)
        (fun j _ => hv j) hk
    refine ⟨hm0, hmV.trans hω.2, ?_⟩
    calc (∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2)
        ≤ ∑ k ∈ Finset.range n, m * martingaleCltConditionalVariance P (ℱ n) (X n) k ω := by
          apply Finset.sum_le_sum
          intro k hk
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hkm k hk) (hv k)
      _ = m * martingaleCltArrayVariance P ℱ X n ω := by
          rw [← Finset.mul_sum]; rfl
      _ ≤ m * C := mul_le_mul_of_nonneg_left hω.2 hm0
      _ = C * m := mul_comm _ _
  have hbd (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ sourceCltMaxVariance P ℱ X n ω ∧
      sourceCltMaxVariance P ℱ X n ω ≤ C := (hpath n).mono fun _ h => ⟨h.1, h.2.1⟩
  -- convergence in probability
  have hLint (ε : ℝ) (n : ℕ) : Integrable (martingaleCltArrayLindeberg P ℱ X ε n) P := by
    unfold martingaleCltArrayLindeberg martingaleCltPrefix
    exact integrable_finsetSum (Finset.range n) (fun _ _ => integrable_condExp)
  have hprob : TendstoInMeasure P (sourceCltMaxVariance P ℱ X) atTop (0 : Ω → ℝ) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    set δ := Real.sqrt (ε/2) with hδdef
    have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hδ2 : δ^2 = ε/2 := Real.sq_sqrt (by positivity)
    have hreal : Tendsto (fun n => P.real {ω | ε/2 ≤ martingaleCltArrayLindeberg P ℱ X δ n ω})
        atTop (𝓝 0) := by
      have hup : Tendsto (fun n => (∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P)/(ε/2))
          atTop (𝓝 0) := by simpa using (hL δ hδ).div_const (ε/2)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => measureReal_nonneg)
      intro n
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
        ((martingaleCltArrayLindeberg_nonneg_le_variance P ℱ X hXm hX2 δ n).mono fun _ h => h.1)
        (hLint δ n) (ε/2)
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hennr : Tendsto (fun n => P {ω | ε/2 ≤ martingaleCltArrayLindeberg P ℱ X δ n ω})
        atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal hreal
      simpa [ofReal_measureReal] using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hennr
      (fun _ => zero_le)
    intro n
    apply measure_mono_ae
    filter_upwards [(source_tlcm_trunc_b_max_bound P ℱ X hXm hX2 δ hδ.le n).2] with ω hω hε'
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg hω.1] at hε' ⊢
    rw [hδ2] at hω
    linarith [hω.2]
  have hL1 : Tendsto (fun n => ∫ ω, sourceCltMaxVariance P ℱ X n ω ∂P) atTop (𝓝 0) :=
    martingaleClt_integral_tendsto_zero_of_bounded_in_probability P _
      (fun n => (sourceCltMaxVariance_measurable P ℱ X n).aestronglyMeasurable) C
      (fun n => (hbd n).mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
      hprob
  have hmaxint (n : ℕ) : Integrable (sourceCltMaxVariance P ℱ X n) P :=
    (integrable_const C).mono' (sourceCltMaxVariance_measurable P ℱ X n).aestronglyMeasurable
      ((hbd n).mono fun _ h => by rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
  have hineq (n : ℕ) : (∫ ω, ∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P (ℱ n) (X n) k ω)^2 ∂P)
      ≤ C * ∫ ω, sourceCltMaxVariance P ℱ X n ω ∂P := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg
    · exact .of_forall fun ω => Finset.sum_nonneg fun k _ => sq_nonneg _
    · exact (hmaxint n).const_mul C
    · exact (hpath n).mono fun _ h => h.2.2
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hb 0).exists
    exact hω.1.trans hω.2
  refine ⟨hprob, hbd, hL1, hineq, ?_⟩
  have hup : Tendsto (fun n => C * ∫ ω, sourceCltMaxVariance P ℱ X n ω ∂P) atTop (𝓝 0) := by
    simpa using hL1.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => integral_nonneg fun ω => Finset.sum_nonneg fun k _ => sq_nonneg _) hineq

end ProSto.Martingales
