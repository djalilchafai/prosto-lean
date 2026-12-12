import ProSto.Martingales.RecruitmentFullSourceTheorem
import ProSto.Martingales.RecruitmentExchangeableRankAtoms
import ProSto.Martingales.RecruitmentOrderPermutation
import ProSto.Martingales.RecruitmentNoTies
import ProSto.Martingales.SnellOptimality

/-! The recruitment example, ch-martingales.tex lines 1055–1101, on the original model:
`Z_1,…,Z_N` iid real scores with an atomless law on an arbitrary probability space.
Candidate `i : Fin N` is the source arrival `i+1`; zero-based ranks `r` denote source ranks
`r+1`; the rank filtration at index `n` is the source `𝓕_{n+1}`.  The source `𝓕_0` and the
source time `0` (with `X_0 = 0`) are made explicit below. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Martingales

section Ranks
variable {Ω : Type*} {N : ℕ}

private def lastEmb {N : ℕ} (i : Fin N) (j : Fin i.val) : Fin N :=
  ⟨j.val, j.isLt.trans i.isLt⟩

/-- Relative rank at most absolute rank (`R_n ≤ A_n`). -/
theorem source_recruitment_relative_le_absolute (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) :
    recruitmentRelativeRankZero Z i ω ≤ recruitmentAbsoluteRankZero Z i ω := by
  classical
  unfold recruitmentRelativeRankZero recruitmentAbsoluteRankZero
  refine Finset.card_le_card_of_injOn (lastEmb i) ?_ ?_
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hj ⊢
    exact hj
  · intro a _ b _ h
    exact Fin.ext (by simpa [lastEmb] using congrArg Fin.val h)

/-- For the last candidate the relative and absolute ranks coincide (`R_N = A_N`). -/
theorem source_recruitment_last_relative_eq_absolute (Z : Fin N → Ω → ℝ) (i : Fin N)
    (hi : i.val + 1 = N) (ω : Ω) :
    recruitmentRelativeRankZero Z i ω = recruitmentAbsoluteRankZero Z i ω := by
  classical
  unfold recruitmentRelativeRankZero recruitmentAbsoluteRankZero
  have hlt : ∀ j : Fin N, Z i ω < Z j ω → j.val < i.val := fun j hj => by
    have hne : j ≠ i := fun h => lt_irrefl _ (h ▸ hj)
    have := j.isLt
    have : j.val ≠ i.val := fun h => hne (Fin.ext h)
    omega
  refine Finset.card_bij (fun a _ => lastEmb i a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a _ b _ h
    exact Fin.ext (by simpa [lastEmb] using congrArg Fin.val h)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨⟨b.val, hlt b hb⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hb

/-- The first candidate is always a record (`R_1 = 1`). -/
theorem source_recruitment_first_rank (Z : Fin N → Ω → ℝ) (i : Fin N) (hi : i.val = 0)
    (ω : Ω) : recruitmentRelativeRankZero Z i ω = 0 := by
  classical
  unfold recruitmentRelativeRankZero
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j
  exact absurd j.isLt (by omega)

end Ranks

/-- The model facts of lines 1055–1072: ranks take values in `{1,…,n}` and `{1,…,N}`,
`R_1 = 1`, `R_N = A_N`, `R_n ≤ A_n`, the absolute ranks form a.s. a uniform random
permutation, and the relative ranks are independent with `R_n` uniform on `{1,…,n}`. -/
theorem source_recruitment_model
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    (∀ i : Fin N, ∀ ω, recruitmentRelativeRankZero Z i ω + 1 ∈ Icc 1 (i.val + 1)) ∧
    (∀ i : Fin N, ∀ ω, recruitmentAbsoluteRankZero Z i ω + 1 ∈ Icc 1 N) ∧
    (∀ i : Fin N, i.val = 0 → ∀ ω, recruitmentRelativeRankZero Z i ω = 0) ∧
    (∀ i : Fin N, i.val + 1 = N → ∀ ω,
      recruitmentRelativeRankZero Z i ω = recruitmentAbsoluteRankZero Z i ω) ∧
    (∀ i : Fin N, ∀ ω, recruitmentRelativeRankZero Z i ω ≤ recruitmentAbsoluteRankZero Z i ω) ∧
    (∀ᵐ ω ∂P, Function.Bijective (fun i => recruitmentAbsoluteRank Z i ω)) ∧
    (∀ σ : Equiv.Perm (Fin N),
      P {ω | ∀ i, recruitmentAbsoluteRank Z i ω = σ i} = (N.factorial : ENNReal)⁻¹) ∧
    iIndepFun (recruitmentRelativeRank Z) P ∧
    (∀ i : Fin N, HasLaw (recruitmentRelativeRank Z i)
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin (i.val + 1)))) P) := by
  refine ⟨fun i ω => ?_, fun i ω => ?_, fun i h ω => source_recruitment_first_rank Z i h ω,
    fun i h ω => source_recruitment_last_relative_eq_absolute Z i h ω,
    source_recruitment_relative_le_absolute Z, ?_, fun σ =>
      recruitment_permutation_atom_probability P μ Z hZ hl hi σ,
    recruitment_relative_rank_independent P μ Z hZ hl hi,
    recruitment_relative_rank_marginal_law P μ Z hZ hl hi⟩
  · have := (recruitmentRelativeRank Z i ω).isLt
    simp only [mem_Icc]
    exact ⟨by omega, by simpa [recruitmentRelativeRank] using this⟩
  · have := recruitmentAbsoluteRankZero_lt Z i ω
    simp only [mem_Icc]; omega
  · filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hω
    exact (recruitment_absolute_rank_injective Z ω hω).bijective_of_finite

/-- The source filtration of lines 1073–1077, with one-based times:
`𝓕_0 = {∅,Ω}` and `𝓕_n = σ(R_1,…,R_n)`. -/
def sourceRecruitmentFiltration {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) :
    MeasurableSpace Ω :=
  if n = 0 then ⊥ else
    ⨆ i : Fin N, ⨆ (_ : i.val + 1 ≤ n),
      MeasurableSpace.comap (recruitmentRelativeRank Z i) inferInstance

/-- The rank filtration at index `0` is trivial, since `R_1` is constant. -/
theorem recruitmentRankFiltration_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) :
    (recruitmentRankFiltration Z hZ 0 : MeasurableSpace Ω) = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup_le fun i => iSup_le fun h0 => ?_
  have h0' : i.val = 0 := by omega
  have : Subsingleton (Fin (i.val + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  intro t ht
  obtain ⟨s, -, rfl⟩ := ht
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, preimage_empty]; exact @MeasurableSet.empty Ω ⊥
  · have : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
    rw [this, preimage_univ]; exact @MeasurableSet.univ Ω ⊥

/-- Lines 1073–1077: the literal source filtration is the rank filtration shifted by one. -/
theorem source_recruitment_filtration {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) :
    sourceRecruitmentFiltration Z 0 = ⊥ ∧
    (∀ n, sourceRecruitmentFiltration Z n = recruitmentRankFiltration Z hZ (n - 1)) ∧
    (∀ n, 1 ≤ n → ∀ i : Fin N, i.val + 1 ≤ n →
      Measurable[sourceRecruitmentFiltration Z n] (recruitmentRelativeRank Z i)) ∧
    Monotone (sourceRecruitmentFiltration Z) := by
  have hshift : ∀ n, sourceRecruitmentFiltration Z n = recruitmentRankFiltration Z hZ (n - 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sourceRecruitmentFiltration, recruitmentRankFiltration_zero]
    · simp only [sourceRecruitmentFiltration, ite_eq_right hn.ne']
      change _ = ⨆ i : Fin N, ⨆ (_ : i.val ≤ n - 1), _
      refine iSup_congr fun i => ?_
      exact iSup_congr_Prop (by omega) (fun _ => rfl)
  refine ⟨by simp [sourceRecruitmentFiltration], hshift, fun n hn i hi => ?_, fun a b hab => ?_⟩
  · rw [hshift]
    exact recruitment_rank_measurable_past Z hZ i (n - 1) (by omega)
  · rw [hshift, hshift]
    exact (recruitmentRankFiltration Z hZ).mono (by omega)

/-- The source process of line 1081–1085 with one-based times: `X_0 = 0` and
`X_n = ℙ(A_n = 1 ∣ 𝓕_n)` for `1 ≤ n ≤ N`. -/
def sourceRecruitmentGain {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  if n = 0 then 0 else recruitmentGain Z (n - 1)

/-- Lines 1082–1085 and 1086–1088: for `1 ≤ n ≤ N`, `X_n` is (the observable version of) the
conditional probability, given `𝓕_n`, that the `n`-th candidate is the best of all `N`. -/
theorem source_recruitment_gain_conditional_probability
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    sourceRecruitmentGain Z 0 = 0 ∧
    ∀ i : Fin N,
      P[{ω | recruitmentAbsoluteRankZero Z i ω = 0}.indicator (fun _ => (1 : ℝ)) |
        sourceRecruitmentFiltration Z (i.val + 1)] = sourceRecruitmentGain Z (i.val + 1) := by
  refine ⟨by simp [sourceRecruitmentGain], fun i => ?_⟩
  rw [(source_recruitment_filtration Z hZ).2.1, sourceRecruitmentGain, ite_eq_right (by omega)]
  simpa using recruitment_conditional_gain_pointwise P μ Z hZ hl hi i

/-- Lines 1079–1080: `{A_n = 1}` depends on future candidates; for every `n < N` it is not in
`𝓕_n`, not even up to a null set, while `{A_N = 1} ∈ 𝓕_N`. -/
theorem source_recruitment_best_not_observed
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) :
    (∀ i : Fin N, i.val + 1 < N → ¬ ∃ s, MeasurableSet[sourceRecruitmentFiltration Z (i.val + 1)] s ∧
        s =ᵐ[P] {ω | recruitmentAbsoluteRankZero Z i ω = 0}) ∧
    (∀ i : Fin N, i.val + 1 = N →
      MeasurableSet[sourceRecruitmentFiltration Z (i.val + 1)]
        {ω | recruitmentAbsoluteRankZero Z i ω = 0}) := by
  classical
  have hF := (source_recruitment_filtration Z hZ).2.1
  constructor
  · rintro i hiN ⟨s, hs, hse⟩
    rw [hF, Nat.add_sub_cancel] at hs
    let F := recruitmentRankFiltration Z hZ
    have hA : MeasurableSet {ω | recruitmentAbsoluteRankZero Z i ω = 0} :=
      measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ i) measurable_const
    have hind : s.indicator (fun _ => (1 : ℝ)) =ᵐ[P]
        {ω | recruitmentAbsoluteRankZero Z i ω = 0}.indicator (fun _ => (1 : ℝ)) :=
      indicator_ae_eq_of_ae_eq_set hse
    have hce : P[{ω | recruitmentAbsoluteRankZero Z i ω = 0}.indicator (fun _ => (1 : ℝ)) | F i.val]
        =ᵐ[P] s.indicator (fun _ => (1 : ℝ)) := by
      refine (condExp_congr_ae hind.symm).trans ?_
      rw [condExp_of_stronglyMeasurable (F.le i.val)
        (stronglyMeasurable_const.indicator hs) ((integrable_const _).indicator (F.le i.val _ hs))]
    rw [recruitment_conditional_gain_pointwise P μ Z hZ hl hi i] at hce
    have hrec : P {ω | recruitmentRelativeRank Z i ω = 0} ≠ 0 := by
      intro h0
      have hpos : 0 < P.real {ω | recruitmentRelativeRank Z i ω = 0} := by
        rw [recruitment_record_probability P μ Z hZ hl hi i]; positivity
      rw [measureReal_def, h0] at hpos
      simp at hpos
    apply hrec
    rw [← nonpos_iff_eq_zero]
    refine (measure_mono_ae ?_).trans (le_of_eq (measure_empty (μ := P)))
    filter_upwards [hce] with ω hω hR
    simp only [recruitmentGain, dite_eq_left i.isLt, indicator_of_mem (show ω ∈ {ω |
      recruitmentRelativeRank Z i ω = 0} from hR), mul_one] at hω
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlt : ((i.val : ℝ) + 1) / N < 1 := by
      rw [div_lt_one hN]; exact_mod_cast hiN
    have hpos : 0 < ((i.val : ℝ) + 1) / N := by positivity
    by_cases hs' : ω ∈ s
    · rw [indicator_of_mem hs'] at hω; linarith
    · rw [indicator_of_notMem hs'] at hω; linarith
  · intro i hiN
    rw [hF, Nat.add_sub_cancel]
    have he : {ω | recruitmentAbsoluteRankZero Z i ω = 0} =
        (recruitmentRelativeRank Z i) ⁻¹' {0} := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, ← source_recruitment_last_relative_eq_absolute Z i hiN ω]
      constructor
      · intro h; exact Fin.ext (by simpa [recruitmentRelativeRank] using h)
      · intro h; simpa [recruitmentRelativeRank] using congrArg Fin.val h
    rw [he]
    exact recruitment_rank_measurable_past Z hZ i i.val le_rfl (measurableSet_singleton _)

/-- Lines 1088–1098: for every stopping time (source values `T+1 ∈ {1,…,N}`),
`ℙ(A_T = 1) = ∑ 𝔼(1_{T=n} 1_{A_n=1}) = ∑ 𝔼(1_{T=n} 𝔼(1_{A_n=1} ∣ 𝓕_n)) = 𝔼(X_T)`. -/
theorem source_recruitment_success_chain
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (T : Ω → ℕ) (hstop : ∀ n, MeasurableSet[recruitmentRankFiltration Z hZ n] {ω | T ω ≤ n})
    (hT : ∀ ω, T ω < N) :
    P.real (recruitmentSuccessEvent Z T) =
      ∑ j : Fin N, ∫ ω, {ω | T ω = j.val}.indicator
        ({ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator (fun _ => (1 : ℝ))) ω ∂P ∧
    (∑ j : Fin N, ∫ ω, {ω | T ω = j.val}.indicator
        ({ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator (fun _ => (1 : ℝ))) ω ∂P) =
      ∑ j : Fin N, ∫ ω, {ω | T ω = j.val}.indicator
        (P[{ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator (fun _ => (1 : ℝ)) |
          recruitmentRankFiltration Z hZ j.val]) ω ∂P ∧
    (∑ j : Fin N, ∫ ω, {ω | T ω = j.val}.indicator
        (P[{ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator (fun _ => (1 : ℝ)) |
          recruitmentRankFiltration Z hZ j.val]) ω ∂P) =
      ∫ ω, sourceRecruitmentGain Z (T ω + 1) ω ∂P := by
  classical
  have hslice (j : Fin N) : MeasurableSet[recruitmentRankFiltration Z hZ j.val] {ω | T ω = j.val} := by
    cases hj : j.val with
    | zero => simpa only [hj, Nat.le_zero] using hstop 0
    | succ k =>
      have he : {ω | T ω = k + 1} = {ω | T ω ≤ k + 1} \ {ω | T ω ≤ k} := by
        ext ω; simp only [Set.mem_sdiff, mem_ofPred_eq]; omega
      rw [he]
      exact (hstop (k + 1)).diff ((recruitmentRankFiltration Z hZ).mono (Nat.le_succ k) _ (hstop k))
  have hsliceA (j : Fin N) : MeasurableSet {ω | T ω = j.val} :=
    (recruitmentRankFiltration Z hZ).le j.val _ (hslice j)
  have hbest (j : Fin N) : Integrable ({ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator
      (fun _ => (1 : ℝ))) P :=
    (integrable_const _).indicator (measurableSet_eq_fun
      (recruitmentAbsoluteRankZero_measurable Z hZ j) (measurable_const (a := (0 : ℕ))))
  have hsucc : MeasurableSet (recruitmentSuccessEvent Z T) := by
    have he : recruitmentSuccessEvent Z T =
        ⋃ j : Fin N, {ω | T ω = j.val ∧ recruitmentAbsoluteRankZero Z j ω = 0} := by
      ext ω; simp [recruitmentSuccessEvent]
    rw [he]
    exact MeasurableSet.iUnion (fun j => (hsliceA j).inter (measurableSet_eq_fun
      (recruitmentAbsoluteRankZero_measurable Z hZ j) (measurable_const (a := (0 : ℕ)))))
  refine ⟨?_, ?_, ?_⟩
  · calc P.real (recruitmentSuccessEvent Z T)
        = ∫ ω, (recruitmentSuccessEvent Z T).indicator (fun _ => (1 : ℝ)) ω ∂P := by
          simp [integral_indicator hsucc]
      _ = ∫ ω, ∑ j : Fin N, {ω | T ω = j.val}.indicator
          ({ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator (fun _ => (1 : ℝ))) ω ∂P :=
          integral_congr_ae (Eventually.of_forall (recruitment_success_indicator_sum Z T hT))
      _ = _ := integral_finsetSum _ (fun j _ => (hbest j).indicator (hsliceA j))
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (hsliceA j), integral_indicator (hsliceA j),
      setIntegral_condExp ((recruitmentRankFiltration Z hZ).le j.val) (hbest j) (hslice j)]
  · have hterm (j : Fin N) : P[{ω | recruitmentAbsoluteRankZero Z j ω = 0}.indicator
        (fun _ => (1 : ℝ)) | recruitmentRankFiltration Z hZ j.val] = recruitmentGain Z j.val :=
      recruitment_conditional_gain_pointwise P μ Z hZ hl hi j
    simp only [hterm]
    rw [← integral_finsetSum _ (fun j _ =>
      (recruitmentGain_integrable P Z hZ j.val).indicator (hsliceA j))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [sourceRecruitmentGain, ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    exact (recruitment_sampled_finite_sum (recruitmentGain Z) T hT ω).symm

/-- Lines 1099–1100: optimizing the stopping rule is the optimal stopping problem for the Snell
envelope of `X`: every stopping rule has success probability at most `𝔼(Y_1)` (source time 1,
index 0 here, where `Y_0 = max(0, 𝔼 Y_1) = 𝔼 Y_1`), and the first contact of the envelope
attains it. -/
theorem source_recruitment_snell_reduction
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (hN : 1 ≤ N) :
    let F := recruitmentRankFiltration Z hZ
    let Tstar := snellFirstContactTime P F (recruitmentGain Z) (N - 1)
    (∀ n, MeasurableSet[F n] {ω | Tstar ω ≤ n}) ∧ (∀ ω, Tstar ω < N) ∧
    P.real (recruitmentSuccessEvent Z Tstar) =
      ∫ ω, snellBackwardValue P F (recruitmentGain Z) (N - 1) 0 ω ∂P ∧
    ∀ T : Ω → ℕ, (∀ n, MeasurableSet[F n] {ω | T ω ≤ n}) → (∀ ω, T ω < N) →
      P.real (recruitmentSuccessEvent Z T) ≤
        ∫ ω, snellBackwardValue P F (recruitmentGain Z) (N - 1) 0 ω ∂P := by
  intro F Tstar
  have ha : ∀ n, n ≤ N - 1 → StronglyMeasurable[F n] (recruitmentGain Z n) :=
    fun n _ => recruitmentGain_adapted Z hZ n
  have hint : ∀ n, n ≤ N - 1 → Integrable (recruitmentGain Z n) P :=
    fun n _ => recruitmentGain_integrable P Z hZ n
  have hopt := snell_first_contact_optimal P F (recruitmentGain Z) (N - 1) ha hint
  have hstop := snellFirstContactTime_isStoppingTime P F (recruitmentGain Z) (N - 1) ha hint
  have hbound : ∀ ω, Tstar ω < N := by
    intro ω
    have hb : Tstar ω ≤ N - 1 := Nat.find_min' _ (by
      rw [snellBackwardValue_eq_after P F (recruitmentGain Z) (N - 1) (N - 1) le_rfl])
    omega
  refine ⟨hstop, hbound, ?_, fun T hs hb => ?_⟩
  · rw [recruitment_stopped_success_integral P μ Z hZ hl hi Tstar hstop hbound, hopt.1]
  · rw [recruitment_stopped_success_integral P μ Z hZ hl hi T hs hb]
    exact (hopt.2.2 T hs (fun ω => by have := hb ω; omega)).2

end ProSto.Martingales
