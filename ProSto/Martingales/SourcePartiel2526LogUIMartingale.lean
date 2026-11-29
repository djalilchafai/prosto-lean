import ProSto.Martingales.SourcePartiel2526DoobLog
import ProSto.Martingales.SourceReversedMartingaleExample
import ProSto.Martingales.AbsoluteValueSubmartingale
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-! partiel-prosto-2025-2026.tex, exercise "Une caractérisation d'une uniforme
intégrabilité logarithmique" (lines 245–298), part 1 (lines 248–277), and its
solution part 1 (lines 636–688).

Indexing convention (as in the accepted modules `IIDEmpiricalSource*`): the Lean
variable `Z j` is the source `Z_{j+1}`.  Hence the source
`M_{n,k} = (n-k+1)^{-1} Σ_{i=1}^{n-k+1} Z_i` is `logUIM Z n k`
(sum over Lean indices `i < n-k+1`), the source
`F_{n,k} = σ(M_{n,k}, Z_i : i ≥ n-k+2)` is `logUIF Z n k` (Lean indices `i ≥ n-k+1`),
the source `S_m = Z_1 + ⋯ + Z_m` is `logUIS Z m = Σ_{i<m} Z i`, and the source
`Z_1` is `Z 0`.  Standing hypotheses: `Z` measurable, integrable, `iIndepFun`, identically
distributed (`IdentDistrib (Z i) (Z j)`).  "`sup_{n≥1} V_n ∈ L¹`" for nonnegative `V_n`
is stated as `∫⁻ ⨆ n, V_n < ∞` (the supremum taken in `[0,∞]`). -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

namespace ProSto.Martingales
noncomputable section

/-- Source `M_{n,k}`. -/
def logUIM {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) : Ω → ℝ :=
  fun ω => (∑ i ∈ Finset.range (n - k + 1), Z i ω) / ((n - k + 1 : ℕ) : ℝ)

/-- Source `F_{n,k} = σ(M_{n,k}, Z_i : i ≥ n-k+2)`. -/
@[instance_reducible] def logUIF {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (logUIM Z n k) inferInstance ⊔
    ⨆ i ∈ Set.Ici (n - k + 1), MeasurableSpace.comap (Z i) inferInstance

/-- Source `S_m = Z_1 + ⋯ + Z_m`. -/
def logUIS {Ω : Type*} (Z : ℕ → Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range m, Z i ω

/-- Source `σ(M_{n,k})`. -/
@[instance_reducible] def logUIG {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (logUIM Z n k) inferInstance

theorem logUIM_eq_mean {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) :
    logUIM Z n k = iidSourceMean Z (n - k) := rfl

theorem partiel2526_comap_div_const {Ω : Type*} (f : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) :
    MeasurableSpace.comap (fun ω => f ω / c) inferInstance =
      MeasurableSpace.comap f inferInstance := by
  apply le_antisymm
  · exact ((Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap f inferInstance] f)
      |>.div_const c).comap_le
  · have hf : f = fun ω => c * (f ω / c) := by funext ω; field_simp
    have hmeas : Measurable[MeasurableSpace.comap (fun ω => f ω / c) inferInstance]
        (fun ω => c * (f ω / c)) :=
      (Measurable.of_comap_le le_rfl).const_mul c
    rw [← hf] at hmeas
    exact hmeas.comap_le

theorem logUIM_comap {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) :
    MeasurableSpace.comap (logUIM Z n k) inferInstance =
      MeasurableSpace.comap (iidSourceBlockSum Z (n - k)) inferInstance :=
  partiel2526_comap_div_const (iidSourceBlockSum Z (n - k)) (by positivity)

theorem logUIF_eq {Ω : Type*} (Z : ℕ → Ω → ℝ) (n k : ℕ) :
    logUIF Z n k = iidSourceEmpiricalSigma Z (n - k) := by
  unfold logUIF iidSourceEmpiricalSigma iidSourceFutureSigma
  rw [logUIM_comap]

/-- Lines 258–263 (the definitions): `M_{n,k} = (n-k+1)^{-1} Σ_{i=1}^{n-k+1} Z_i = S_{n-k+1}/(n-k+1)`,
`F_{n,k} = σ(M_{n,k}, Z_i : i ≥ n-k+2)`, which is also `σ(S_{n-k+1}, Z_i : i ≥ n-k+2)`, a
sub-σ-algebra of the ambient one when the `Z_i` are measurable. -/
theorem source_partiel2526_logui_definitions {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Z : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (Z k)) (n k : ℕ) :
    (∀ ω, logUIM Z n k ω = (∑ i ∈ Finset.range (n - k + 1), Z i ω) / ((n - k + 1 : ℕ) : ℝ)) ∧
    (∀ ω, logUIM Z n k ω = logUIS Z (n - k + 1) ω / ((n - k + 1 : ℕ) : ℝ)) ∧
    logUIF Z n k = MeasurableSpace.comap (logUIM Z n k) inferInstance ⊔
      ⨆ i ∈ Set.Ici (n - k + 1), MeasurableSpace.comap (Z i) inferInstance ∧
    logUIF Z n k = iidSourceEmpiricalSigma Z (n - k) ∧ logUIF Z n k ≤ mΩ := by
  refine ⟨fun ω => rfl, fun ω => rfl, rfl, logUIF_eq Z n k, ?_⟩
  rw [logUIF_eq]; exact iidSourceEmpiricalSigma_le Z hm _

section Model

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : ℕ → Ω → ℝ}

/-! ### Question 1(a) (lines 258–265) and solution (lines 638–647) -/

/-- Lines 264–265: `E(Z_i | M_{n,k}) = M_{n,k}` for `n ≥ 1`, `1 ≤ k ≤ n`,
`1 ≤ i ≤ n-k+1` (Lean `i < n-k+1`). -/
theorem source_partiel2526_logui_q1a (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n k i : ℕ) (_hk : 1 ≤ k) (_hkn : k ≤ n)
    (hik : i < n - k + 1) :
    μ[Z i | logUIG Z n k] =ᵐ[μ] logUIM Z n k := by
  unfold logUIG
  rw [logUIM_comap, logUIM_eq_mean]
  exact (iidSource_simple_condExp_summand Z hm hint hi heq (n - k) i hik).trans
    (iidSource_simple_condExp_mean Z hm hint hi heq (n - k))

/-- Lines 641–647, each equality of the display (a.s.), with `G = σ(M_{n,k})`:
`M_{n,k} = E(M_{n,k}|M_{n,k}) = (n-k+1)^{-1} Σ_i E(Z_i|M_{n,k})
 = (n-k+1)^{-1} Σ_i E(Z_1|M_{n,k}) = E(Z_1|M_{n,k})`. -/
theorem source_partiel2526_logui_q1a_display (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n k : ℕ) :
    logUIM Z n k = μ[logUIM Z n k | logUIG Z n k] ∧
    μ[logUIM Z n k | logUIG Z n k] =ᵐ[μ]
      (fun ω => (∑ i ∈ Finset.range (n - k + 1), μ[Z i | logUIG Z n k] ω) /
        ((n - k + 1 : ℕ) : ℝ)) ∧
    (fun ω => (∑ i ∈ Finset.range (n - k + 1), μ[Z i | logUIG Z n k] ω) /
        ((n - k + 1 : ℕ) : ℝ)) =ᵐ[μ]
      (fun ω => (∑ _i ∈ Finset.range (n - k + 1), μ[Z 0 | logUIG Z n k] ω) /
        ((n - k + 1 : ℕ) : ℝ)) ∧
    (fun ω => (∑ _i ∈ Finset.range (n - k + 1), μ[Z 0 | logUIG Z n k] ω) /
        ((n - k + 1 : ℕ) : ℝ)) = μ[Z 0 | logUIG Z n k] := by
  have hMm : Measurable (logUIM Z n k) :=
    (Finset.measurable_sum _ fun i _ => hm i).div_const _
  have hG : logUIG Z n k ≤ mΩ := hMm.comap_le
  have hMint : Integrable (logUIM Z n k) μ := iidSourceMean_integrable Z hint (n - k)
  set c : ℝ := ((n - k + 1 : ℕ) : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨(condExp_of_stronglyMeasurable hG
      (Measurable.of_comap_le le_rfl).stronglyMeasurable hMint).symm, ?_, ?_, ?_⟩
  · have hfun : logUIM Z n k = c⁻¹ • ∑ i ∈ Finset.range (n - k + 1), Z i := by
      funext ω; simp [logUIM, Finset.sum_apply, div_eq_inv_mul, hc]
    rw [hfun]
    filter_upwards [condExp_smul (μ := μ) c⁻¹ (∑ i ∈ Finset.range (n - k + 1), Z i) (logUIG Z n k),
      condExp_finsetSum (μ := μ) (s := Finset.range (n - k + 1)) (fun i _ => hint i)
        (logUIG Z n k)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul, Finset.sum_apply, div_eq_inv_mul]
  · have hall : ∀ᵐ ω ∂μ, ∀ i, i < n - k + 1 →
        μ[Z i | logUIG Z n k] ω = μ[Z 0 | logUIG Z n k] ω := by
      apply ae_all_iff.mpr; intro i
      by_cases hik : i < n - k + 1
      · have h := iidSource_simple_condExp_summand Z hm hint hi heq (n - k) i hik
        unfold logUIG; rw [logUIM_comap]
        exact h.mono fun ω h _ => h
      · exact ae_of_all μ fun _ h => (hik h).elim
    filter_upwards [hall] with ω hω
    congr 1
    exact Finset.sum_congr rfl fun i hi => hω i (Finset.mem_range.mp hi)
  · funext ω
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    rw [hc]; ring

/-! ### The printed index range of line 640 (false as written) -/

/-- Line 640 prints `E(Z_i | M_{n,k}) = E(Z_1 | M_{n,k})` "pour tous `n ≥ 1` et
`1 ≤ i ≤ k ≤ n`".  For `n = k = 2`, `i = 2` (Lean `Z 1`), `M_{2,2} = Z_1` and the identity
forces `Z_1` to be a.s. constant (equal to `E Z_2`). -/
theorem source_partiel2526_logui_printed_range_forces_constant (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (h : μ[Z 1 | logUIG Z 2 2] =ᵐ[μ] μ[Z 0 | logUIG Z 2 2]) :
    Z 0 =ᵐ[μ] fun _ => ∫ ω, Z 1 ω ∂μ := by
  have hM : logUIM Z 2 2 = Z 0 := by funext ω; simp [logUIM]
  have hG : logUIG Z 2 2 = MeasurableSpace.comap (Z 0) inferInstance := by
    unfold logUIG; rw [hM]
  rw [hG] at h
  have hle : MeasurableSpace.comap (Z 0) inferInstance ≤ mΩ := (hm 0).comap_le
  have h0 : μ[Z 0 | MeasurableSpace.comap (Z 0) inferInstance] = Z 0 :=
    condExp_of_stronglyMeasurable hle (Measurable.of_comap_le le_rfl).stronglyMeasurable (hint 0)
  have hind : Indep (MeasurableSpace.comap (Z 1) inferInstance)
      (MeasurableSpace.comap (Z 0) inferInstance) μ :=
    (hi.indepFun (show (1 : ℕ) ≠ 0 by decide))
  have h1 := condExp_indep_eq (hm 1).comap_le hle
    (Measurable.of_comap_le le_rfl).stronglyMeasurable hind
  rw [h0] at h
  exact h.symm.trans h1

/-- The printed range is false: on `Ω = ℝ^ℕ` with the product of standard Gaussian
laws, the coordinates `Z_j(ω) = ω_j` are i.i.d. integrable, and the printed identity fails
at `n = k = 2`, `i = 2`. -/
theorem source_partiel2526_logui_printed_range_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
    let W : ℕ → (ℕ → ℝ) → ℝ := fun j ω => ω j
    (∀ k, Measurable (W k)) ∧ (∀ k, Integrable (W k) P) ∧ iIndepFun W P ∧
    (∀ i j, IdentDistrib (W i) (W j) P P) ∧
    ¬ (∀ n k i : ℕ, 1 ≤ n → 1 ≤ i → i ≤ k → k ≤ n →
        P[W (i - 1) | logUIG W n k] =ᵐ[P] P[W 0 | logUIG W n k]) := by
  intro P W
  have hm : ∀ k, Measurable (W k) := fun k => measurable_pi_apply k
  have hmap : ∀ k, P.map (W k) = gaussianReal 0 1 := fun k =>
    Measure.infinitePi_map_eval _ k
  have hint : ∀ k, Integrable (W k) P := fun k => by
    have : Integrable id (P.map (W k)) := by rw [hmap k]; exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' 1 ENNReal.one_ne_top)
    exact (integrable_map_measure aestronglyMeasurable_id (hm k).aemeasurable).1 this
  have hi : iIndepFun W P := iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id
  have heq : ∀ i j, IdentDistrib (W i) (W j) P P := fun i j =>
    ⟨(hm i).aemeasurable, (hm j).aemeasurable, by rw [hmap i, hmap j]⟩
  refine ⟨hm, hint, hi, heq, fun hall => ?_⟩
  have h := source_partiel2526_logui_printed_range_forces_constant hm hint hi
    (hall 2 2 2 (by decide) (by decide) le_rfl le_rfl)
  -- `W 0` has a Gaussian law, which has no atoms
  set c := ∫ ω, W 1 ω ∂P
  have hnull : P {ω | W 0 ω = c} = 0 := by
    have : P {ω | W 0 ω = c} = (P.map (W 0)) {c} := by
      rw [Measure.map_apply (hm 0) (measurableSet_singleton c)]; rfl
    rw [this, hmap 0]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton c
  have hfull : P {ω | W 0 ω = c} = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_eq_fun (hm 0) measurable_const)]
    exact measure_mono_null (fun ω (hω : ¬ W 0 ω = c) => hω) (ae_iff.1 h)
  rw [hnull] at hfull
  exact zero_ne_one hfull

/-! ### Question 1(b) (lines 266–268) and solution (lines 648–669) -/

theorem logUIF_le (hm : ∀ k, Measurable (Z k)) (n k : ℕ) : logUIF Z n k ≤ mΩ := by
  rw [logUIF_eq]; exact iidSourceEmpiricalSigma_le Z hm _

theorem logUIF_mono (n : ℕ) {k k' : ℕ} (hkk : k ≤ k') : logUIF Z n k ≤ logUIF Z n k' := by
  rw [logUIF_eq, logUIF_eq]
  exact iidSourceEmpiricalSigma_decreasing Z (by omega)

theorem logUIM_measurable_F (n k : ℕ) : Measurable[logUIF Z n k] (logUIM Z n k) := by
  rw [logUIF_eq, logUIM_eq_mean]; exact iidSourceMean_measurable Z _

/-- For fixed `n`, the Lean-indexed filtration `j ↦ F_{n,j+1}` (source `k = j+1`; for
`j ≥ n` it stays equal to `F_{n,n}`). -/
def logUIFiltration (hm : ∀ k, Measurable (Z k)) (n : ℕ) : Filtration ℕ mΩ where
  seq j := logUIF Z n (j + 1)
  mono' _ _ h := logUIF_mono n (by omega)
  le' j := logUIF_le hm n (j + 1)

theorem logUIM_condExp (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) {k k' : ℕ} (hkk : k ≤ k') :
    μ[logUIM Z n k' | logUIF Z n k] =ᵐ[μ] logUIM Z n k := by
  rw [logUIF_eq, logUIM_eq_mean, logUIM_eq_mean]
  have h1 := condExp_congr_ae (m := iidSourceEmpiricalSigma Z (n - k))
    (iidSource_empirical_condExp_representation Z hm hint hi heq (n - k')).symm
  have ht := condExp_condExp_of_le (iidSourceEmpiricalSigma_decreasing Z
      (show n - k' ≤ n - k by omega)) (iidSourceEmpiricalSigma_le Z hm (n - k')) (μ := μ) (f := Z 0)
  exact h1.trans (ht.trans (iidSource_empirical_condExp_representation Z hm hint hi heq (n - k)))

/-- Lines 266–268: for every `n ≥ 1`, `(F_{n,k})_{1≤k≤n}` is a filtration (increasing
family of sub-σ-algebras of the ambient σ-algebra) and `(M_{n,k})_{1≤k≤n}` is an adapted
integrable martingale for it; in Mathlib's form, `j ↦ M_{n,j+1}` is a `Martingale` for the
filtration `j ↦ F_{n,j+1}`. -/
theorem source_partiel2526_logui_q1b (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) (_hn : 1 ≤ n) :
    (∀ k k', 1 ≤ k → k ≤ k' → k' ≤ n → logUIF Z n k ≤ logUIF Z n k') ∧
    (∀ k, 1 ≤ k → k ≤ n → logUIF Z n k ≤ mΩ) ∧
    (∀ k, 1 ≤ k → k ≤ n →
      StronglyMeasurable[logUIF Z n k] (logUIM Z n k) ∧ Integrable (logUIM Z n k) μ) ∧
    (∀ k k', 1 ≤ k → k ≤ k' → k' ≤ n → μ[logUIM Z n k' | logUIF Z n k] =ᵐ[μ] logUIM Z n k) ∧
    Martingale (fun j => logUIM Z n (j + 1)) (logUIFiltration hm n) μ := by
  refine ⟨fun k k' _ hkk _ => logUIF_mono n hkk, fun k _ _ => logUIF_le hm n k,
    fun k _ _ => ⟨(logUIM_measurable_F n k).stronglyMeasurable,
      iidSourceMean_integrable Z hint (n - k)⟩,
    fun k k' _ hkk _ => logUIM_condExp hm hint hi heq n hkk, ?_⟩
  refine ⟨fun j => (logUIM_measurable_F n (j + 1)).stronglyMeasurable, fun i j hij => ?_⟩
  exact logUIM_condExp hm hint hi heq n (by omega)

omit [IsProbabilityMeasure μ] in
/-- Lines 648–654: the recursion
`M_{n,k+1} = (n-k+1)/(n-k) M_{n,k} - Z_{n-k+1}/(n-k)` (`1 ≤ k < n`) and `M_{n,k} ∈ L¹`. -/
theorem source_partiel2526_logui_q1b_recursion (hint : ∀ k, Integrable (Z k) μ) (n : ℕ) :
    (∀ k, 1 ≤ k → k < n → logUIM Z n (k + 1) =
      fun ω => ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * logUIM Z n k ω -
        Z (n - k) ω / ((n - k : ℕ) : ℝ)) ∧
    (∀ k, 1 ≤ k → k ≤ n → Integrable (logUIM Z n k) μ) := by
  refine ⟨fun k _ hkn => ?_, fun k _ _ => iidSourceMean_integrable Z hint (n - k)⟩
  funext ω
  have h1 : n - (k + 1) + 1 = n - k := by omega
  have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  simp only [logUIM, h1, Finset.sum_range_succ]
  have hpos' : (0 : ℝ) < ((n - k + 1 : ℕ) : ℝ) := by positivity
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- Line 663: `(Z_i)_{i ≥ n-k+2}` and `(M_{n,k}, Z_{n-k+1})` are independent. -/
theorem source_partiel2526_logui_q1b_independence (hm : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (n k : ℕ) :
    Indep (MeasurableSpace.comap (logUIM Z n k) inferInstance ⊔
        MeasurableSpace.comap (Z (n - k)) inferInstance)
      (⨆ i ∈ Set.Ici (n - k + 1), MeasurableSpace.comap (Z i) inferInstance) μ := by
  have hpast := iidSource_past_future_independent Z hm hi (n - k)
  refine indep_of_indep_of_le_left hpast (sup_le ?_ ?_)
  · rw [logUIM_comap]; exact (iidSourceBlockSum_past_measurable Z (n - k)).comap_le
  · exact (iidSourcePastSigma_coordinate Z (n - k) (n - k) (by omega)).comap_le

/-- Lines 655–669, each equality of the displays (a.s.), for `1 ≤ k < n`, with
`a = (n-k+1)/(n-k)`, `b = 1/(n-k)`:
`E(M_{n,k+1}|F_{n,k}) = E(a M_{n,k} - b Z_{n-k+1} | F_{n,k})
 = a M_{n,k} - b E(Z_{n-k+1}|F_{n,k}) = a M_{n,k} - b E(Z_{n-k+1}|M_{n,k})
 = a M_{n,k} - b M_{n,k} = M_{n,k}`. -/
theorem source_partiel2526_logui_q1b_display (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    let a : ℝ := ((n - k + 1 : ℕ) : ℝ) / ((n - k : ℕ) : ℝ)
    let b : ℝ := 1 / ((n - k : ℕ) : ℝ)
    μ[logUIM Z n (k + 1) | logUIF Z n k] =
        μ[fun ω => a * logUIM Z n k ω - Z (n - k) ω / ((n - k : ℕ) : ℝ) | logUIF Z n k] ∧
    μ[fun ω => a * logUIM Z n k ω - Z (n - k) ω / ((n - k : ℕ) : ℝ) | logUIF Z n k] =ᵐ[μ]
        (fun ω => a * logUIM Z n k ω - b * μ[Z (n - k) | logUIF Z n k] ω) ∧
    (fun ω => a * logUIM Z n k ω - b * μ[Z (n - k) | logUIF Z n k] ω) =ᵐ[μ]
        (fun ω => a * logUIM Z n k ω - b * μ[Z (n - k) | logUIG Z n k] ω) ∧
    (fun ω => a * logUIM Z n k ω - b * μ[Z (n - k) | logUIG Z n k] ω) =ᵐ[μ]
        (fun ω => a * logUIM Z n k ω - b * logUIM Z n k ω) ∧
    (fun ω => a * logUIM Z n k ω - b * logUIM Z n k ω) = logUIM Z n k ∧
    μ[logUIM Z n (k + 1) | logUIF Z n k] =ᵐ[μ] logUIM Z n k := by
  intro a b
  have hF := logUIF_le hm n k
  have hMint : Integrable (logUIM Z n k) μ := iidSourceMean_integrable Z hint (n - k)
  have hrec := (source_partiel2526_logui_q1b_recursion hint n).1 k hk hkn
  refine ⟨by rw [hrec], ?_, ?_, ?_, ?_, logUIM_condExp hm hint hi heq n (Nat.le_succ k)⟩
  · have hfun : (fun ω => a * logUIM Z n k ω - Z (n - k) ω / ((n - k : ℕ) : ℝ)) =
        a • logUIM Z n k - b • Z (n - k) := by
      funext ω; simp [b, div_eq_inv_mul]
    rw [hfun]
    have hself : μ[logUIM Z n k | logUIF Z n k] = logUIM Z n k :=
      condExp_of_stronglyMeasurable hF (logUIM_measurable_F n k).stronglyMeasurable hMint
    filter_upwards [condExp_sub (hMint.smul a) ((hint (n - k)).smul b) (logUIF Z n k),
      condExp_smul (μ := μ) a (logUIM Z n k) (logUIF Z n k),
      condExp_smul (μ := μ) b (Z (n - k)) (logUIF Z n k)] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, hself]
    simp
  · have h := (source_empirical_enlargement_instance Z hm hint hi (n - k) (n - k)
      (by omega)).2.2
    rw [← logUIF_eq] at h
    have hG : logUIG Z n k = MeasurableSpace.comap (iidSourceBlockSum Z (n - k)) inferInstance :=
      logUIM_comap Z n k
    rw [hG]
    filter_upwards [h] with ω hω
    rw [hω]
  · filter_upwards [source_partiel2526_logui_q1a hm hint hi heq n k (n - k) hk hkn.le
      (by omega)] with ω hω
    rw [hω]
  · funext ω
    have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
    have h1 : ((n - k + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [a, b, h1]
    field_simp
    ring

/-! ### Question 1(c) (lines 269–277) and solution (lines 670–688) -/

omit [IsProbabilityMeasure μ] in
theorem partiel2526_ofReal_sup' (f : ℕ → ℝ) (m : ℕ) :
    ENNReal.ofReal ((Finset.range (m + 1)).sup' Finset.nonempty_range_add_one f) =
      ⨆ j ∈ Finset.range (m + 1), ENNReal.ofReal (f j) := by
  apply le_antisymm
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one f
    rw [he]; exact le_iSup₂_of_le j hj le_rfl
  · exact iSup₂_le fun j hj => ENNReal.ofReal_le_ofReal (Finset.le_sup' f hj)

omit [IsProbabilityMeasure μ] in
theorem partiel2526_reindex_succ (g : ℕ → ℝ≥0∞) (n : ℕ) :
    ⨆ j ∈ Finset.range n, g (j + 1) = ⨆ k ∈ Finset.Icc 1 n, g k := by
  apply le_antisymm
  · exact iSup₂_le fun j hj => le_iSup₂_of_le (j + 1)
      (by simp at hj ⊢; omega) le_rfl
  · refine iSup₂_le fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    refine le_iSup₂_of_le (k - 1) (by simp; omega) ?_
    rw [show k - 1 + 1 = k by omega]

omit [IsProbabilityMeasure μ] in
theorem logUIM_abs_eq (n k : ℕ) (ω : Ω) :
    |logUIM Z n k ω| = |logUIS Z (n - k + 1) ω| / ((n - k + 1 : ℕ) : ℝ) := by
  simp only [logUIM, logUIS, abs_div, Nat.abs_cast]

omit [IsProbabilityMeasure μ] in
/-- `max_{1≤k≤n} |M_{n,k}| = max_{1≤k≤n} |S_k|/k` (since `M_{n,k} = S_{n-k+1}/(n-k+1)`). -/
theorem logUI_max_M_eq_max_S (n : ℕ) (ω : Ω) :
    ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal |logUIM Z n k ω| =
      ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) := by
  apply le_antisymm
  · refine iSup₂_le fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [logUIM_abs_eq]
    exact le_iSup₂_of_le (n - k + 1) (by simp; omega) le_rfl
  · refine iSup₂_le fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    refine le_iSup₂_of_le (n - k + 1) (by simp; omega) ?_
    rw [logUIM_abs_eq, show n - (n - k + 1) + 1 = k by omega]

omit [IsProbabilityMeasure μ] in
theorem logUIM_self (n : ℕ) : logUIM Z n n = Z 0 := by
  funext ω; simp [logUIM]

/-- Lines 670–677: `(|M_{n,k}|)_{1≤k≤n}` is a nonnegative submartingale, and the logarithmic
Doob inequality of the previous exercise gives
`E(max_{1≤k≤n} |M_{n,k}|) ≤ e/(e-1) (1 + E(|M_{n,n}| log⁺|M_{n,n}|))
 = e/(e-1) (1 + E(|Z_1| log⁺|Z_1|))` (expectations in `[0,∞]`). -/
theorem source_partiel2526_logui_q1c_doob (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) (n : ℕ) (hn : 1 ≤ n) :
    Submartingale (fun j ω => |logUIM Z n (j + 1) ω|) (logUIFiltration hm n) μ ∧
    ∫⁻ ω, ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal |logUIM Z n k ω| ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (|logUIM Z n n ω| * log⁺ |logUIM Z n n ω|) ∂μ) ∧
    ∫⁻ ω, ENNReal.ofReal (|logUIM Z n n ω| * log⁺ |logUIM Z n n ω|) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ := by
  have hmart := (source_partiel2526_logui_q1b hm hint hi heq n hn).2.2.2.2
  have hsub : Submartingale (fun j ω => |logUIM Z n (j + 1) ω|) (logUIFiltration hm n) μ :=
    abs_of_martingale_is_submartingale μ _ _ hmart fun j => (hmart.integrable j).abs
  have hpos : (0 : ℕ → Ω → ℝ) ≤ fun j ω => |logUIM Z n (j + 1) ω| :=
    fun j ω => abs_nonneg _
  refine ⟨hsub, ?_, by rw [logUIM_self]⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := source_partiel2526_doblog_q3_lintegral hsub hpos m
  have hstar : ∀ ω, ENNReal.ofReal (partiel2526DoobStar (fun j ω => |logUIM Z (m+1) (j + 1) ω|)
      m ω) = ⨆ k ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal |logUIM Z (m+1) k ω| := fun ω => by
    unfold partiel2526DoobStar
    rw [partiel2526_ofReal_sup', partiel2526_reindex_succ (fun k => ENNReal.ofReal |logUIM Z (m+1) k ω|)]
  simp only [hstar] at h
  exact h

/-- Source `sup_{n≥1} |S_n|/n` (in `[0,∞]`). -/
def logUISupS {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (|logUIS Z (n + 1) ω| / ((n + 1 : ℕ) : ℝ))

/-- Source `sup_{n≥1} |Z_n|/n` (in `[0,∞]`; Lean `Z n` is the source `Z_{n+1}`). -/
def logUISupZ {Ω : Type*} (Z : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (|Z n ω| / ((n + 1 : ℕ) : ℝ))

omit [IsProbabilityMeasure μ] in
theorem logUISupS_eq_iSup_max (ω : Ω) :
    logUISupS Z ω = ⨆ N : ℕ, ⨆ k ∈ Finset.Icc 1 N, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) := by
  apply le_antisymm
  · refine iSup_le fun n => ?_
    refine le_iSup_of_le (n + 1) (le_iSup₂_of_le (n + 1) (by simp) le_rfl)
  · refine iSup_le fun N => iSup₂_le fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    refine le_iSup_of_le (k - 1) ?_
    rw [show k - 1 + 1 = k by omega]

omit [IsProbabilityMeasure μ] in
theorem logUIS_measurable (hm : ∀ k, Measurable (Z k)) (k : ℕ) : Measurable (logUIS Z k) :=
  Finset.measurable_sum _ fun i _ => hm i

/-- Lines 678–687: since `M_{n,k} = S_{n-k+1}/(n-k+1)`,
`E(max_{1≤k≤n} |S_k|/k) ≤ e/(e-1)(1 + E(|Z_1| log⁺|Z_1|))` for every `n ≥ 1`, and by monotone
convergence `E(sup_{n≥1} |S_n|/n) ≤ e/(e-1)(1 + E(|Z_1| log⁺|Z_1|))` (expectations in `[0,∞]`). -/
theorem source_partiel2526_logui_q1c_bound (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (∀ n, 1 ≤ n → ∀ ω, ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal |logUIM Z n k ω| =
        ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ))) ∧
    (∀ n, 1 ≤ n → ∫⁻ ω, ⨆ k ∈ Finset.Icc 1 n, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ)) ∧
    ∫⁻ ω, logUISupS Z ω ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ) := by
  have hfin : ∀ n, 1 ≤ n → ∫⁻ ω, ⨆ k ∈ Finset.Icc 1 n,
      ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) *
        (1 + ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ) := by
    intro n hn
    obtain ⟨_, h1, h2⟩ := source_partiel2526_logui_q1c_doob hm hint hi heq n hn
    rw [← h2]
    simp only [← logUI_max_M_eq_max_S] at h1 ⊢
    exact h1
  refine ⟨fun n _ ω => logUI_max_M_eq_max_S n ω, hfin, ?_⟩
  have hmeas : ∀ N, Measurable fun ω =>
      ⨆ k ∈ Finset.Icc 1 N, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) := fun N =>
    Measurable.iSup fun k => Measurable.iSup_Prop _
      (ENNReal.measurable_ofReal.comp ((logUIS_measurable hm k).abs.div_const _))
  have hmono : Monotone fun N ω =>
      ⨆ k ∈ Finset.Icc 1 N, ENNReal.ofReal (|logUIS Z k ω| / (k : ℝ)) := by
    intro N N' hNN ω
    exact biSup_mono fun k hk => by simp at hk ⊢; omega
  simp only [logUISupS_eq_iSup_max]
  rw [lintegral_iSup hmeas hmono]
  refine iSup_le fun N => ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  · exact hfin N h

/-- Line 688: `|Z_n| = |S_n - S_{n-1}| ≤ |S_n| + |S_{n-1}|` (Lean: `Z n = S_{n+1} - S_n`),
hence `sup_{n≥1} |Z_n|/n ≤ 2 sup_{n≥1} |S_n|/n`. -/
theorem source_partiel2526_logui_q1c_second (Z : ℕ → Ω → ℝ) :
    (∀ n ω, |Z n ω| = |logUIS Z (n + 1) ω - logUIS Z n ω| ∧
      |logUIS Z (n + 1) ω - logUIS Z n ω| ≤ |logUIS Z (n + 1) ω| + |logUIS Z n ω|) ∧
    ∀ ω, logUISupZ Z ω ≤ 2 * logUISupS Z ω := by
  refine ⟨fun n ω => ⟨by simp [logUIS, Finset.sum_range_succ], abs_sub _ _⟩, fun ω => ?_⟩
  refine iSup_le fun n => ?_
  have hS : ∀ j : ℕ, ENNReal.ofReal (|logUIS Z (j + 1) ω| / ((j + 1 : ℕ) : ℝ)) ≤ logUISupS Z ω :=
    fun j => le_iSup (fun j : ℕ => ENNReal.ofReal (|logUIS Z (j + 1) ω| / ((j + 1 : ℕ) : ℝ))) j
  have hZ : Z n ω = logUIS Z (n + 1) ω - logUIS Z n ω := by simp [logUIS, Finset.sum_range_succ]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have : |Z 0 ω| / ((0 + 1 : ℕ) : ℝ) = |logUIS Z (0 + 1) ω| / ((0 + 1 : ℕ) : ℝ) := by
      simp [logUIS]
    rw [this, two_mul]
    exact (hS 0).trans le_self_add
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hj : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hle : |Z (j + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ) ≤
        |logUIS Z (j + 1 + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ) +
          |logUIS Z (j + 1) ω| / ((j + 1 : ℕ) : ℝ) := by
      rw [hZ]
      calc |logUIS Z (j + 1 + 1) ω - logUIS Z (j + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ)
          ≤ (|logUIS Z (j + 1 + 1) ω| + |logUIS Z (j + 1) ω|) / ((j + 1 + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (abs_sub _ _) hpos.le
        _ = |logUIS Z (j + 1 + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ) +
            |logUIS Z (j + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ) := add_div _ _ _
        _ ≤ _ := by
            gcongr
            · exact_mod_cast Nat.le_succ _
    calc ENNReal.ofReal (|Z (j + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ))
        ≤ ENNReal.ofReal (|logUIS Z (j + 1 + 1) ω| / ((j + 1 + 1 : ℕ) : ℝ)) +
          ENNReal.ofReal (|logUIS Z (j + 1) ω| / ((j + 1 : ℕ) : ℝ)) :=
          (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
      _ ≤ logUISupS Z ω + logUISupS Z ω := add_le_add (hS (j + 1)) (hS j)
      _ = 2 * logUISupS Z ω := (two_mul _).symm

/-- Lines 269–277 and 670–688: `Z_1 log⁺|Z_1| ∈ L¹ ⇒ sup_{n≥1} |S_n|/n ∈ L¹ ⇒
sup_{n≥1} |Z_n|/n ∈ L¹`. -/
theorem source_partiel2526_logui_q1c (hm : ∀ k, Measurable (Z k))
    (hint : ∀ k, Integrable (Z k) μ) (hi : iIndepFun Z μ)
    (heq : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    (Integrable (fun ω => Z 0 ω * log⁺ |Z 0 ω|) μ → ∫⁻ ω, logUISupS Z ω ∂μ < ∞) ∧
    (∫⁻ ω, logUISupS Z ω ∂μ < ∞ → ∫⁻ ω, logUISupZ Z ω ∂μ < ∞) := by
  refine ⟨fun hI => ?_, fun hS => ?_⟩
  · refine ((source_partiel2526_logui_q1c_bound hm hint hi heq).2.2).trans_lt ?_
    have hL : ∫⁻ ω, ENNReal.ofReal (|Z 0 ω| * log⁺ |Z 0 ω|) ∂μ < ∞ := by
      have h := hI.abs.lintegral_lt_top
      convert h using 3 with ω
      rw [abs_mul, abs_of_nonneg (Real.posLog_nonneg (x := |Z 0 ω|))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hL⟩)
  · calc ∫⁻ ω, logUISupZ Z ω ∂μ ≤ ∫⁻ ω, 2 * logUISupS Z ω ∂μ :=
          lintegral_mono fun ω => (source_partiel2526_logui_q1c_second Z).2 ω
      _ = 2 * ∫⁻ ω, logUISupS Z ω ∂μ := lintegral_const_mul' _ _ (by simp)
      _ < ∞ := ENNReal.mul_lt_top (by simp) hS

end Model

end
end ProSto.Martingales
