import ProSto.Martingales.SourceRecruitmentThresholdSuccess

/-! The steps of the proof of the recruitment theorem, ch-martingales.tex lines 1127–1171,
on the original iid atomless-score model, zero-based conventions of
`SourceRecruitmentExample` (index `n` here is the source time `n+1`). -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
noncomputable section
namespace ProSto.Martingales

/-- `σ(R_n,…,R_N)` for source time `n = k+1`. -/
def recruitmentRankAlgebraFrom {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ j : Fin N, ⨆ (_ : k ≤ j.val), MeasurableSpace.comap (recruitmentRelativeRank Z j) inferInstance

/-- `σ(R_m,…,R_{n-1})` for source times `m = a+1`, `n = k+1`. -/
def recruitmentRankAlgebraBetween {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ) (a k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ l : Fin N, ⨆ (_ : a ≤ l.val ∧ l.val < k),
    MeasurableSpace.comap (recruitmentRelativeRank Z l) inferInstance

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
  (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
  (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
  (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
include μ hZ hl hi

/-- Lines 1128–1131: for `1 ≤ n ≤ N`, `X_n = (n/N) 1_{R_n=1}`, and this is the conditional
probability of `{A_n = 1}` given `𝓕_n`. -/
theorem source_recruitment_gain_formula :
    ∀ n, 1 ≤ n → n ≤ N →
      sourceRecruitmentGain Z n =
        (fun ω => ((n : ℝ) / N) * {ω | ∃ h : n - 1 < N,
          recruitmentRelativeRank Z ⟨n - 1, h⟩ ω = 0}.indicator (fun _ => (1 : ℝ)) ω) ∧
      sourceRecruitmentGain Z n =
        P[{ω | ∃ h : n - 1 < N, recruitmentAbsoluteRankZero Z ⟨n - 1, h⟩ ω = 0}.indicator
          (fun _ => (1 : ℝ)) | sourceRecruitmentFiltration Z n] := by
  intro n hn hnN
  have hlt : n - 1 < N := by omega
  have hA : {ω | ∃ h : n - 1 < N, recruitmentAbsoluteRankZero Z ⟨n - 1, h⟩ ω = 0} =
      {ω | recruitmentAbsoluteRankZero Z ⟨n - 1, hlt⟩ ω = 0} := by ext ω; simp [hlt]
  have hR : {ω | ∃ h : n - 1 < N, recruitmentRelativeRank Z ⟨n - 1, h⟩ ω = 0} =
      {ω | recruitmentRelativeRank Z ⟨n - 1, hlt⟩ ω = 0} := by ext ω; simp [hlt]
  rw [hA, hR]
  constructor
  · funext ω
    simp only [sourceRecruitmentGain, ite_eq_right (show n ≠ 0 by omega), recruitmentGain, dite_eq_left hlt]
    congr 2
    push_cast [show n - 1 + 1 = n by omega, Nat.cast_sub hn]
    ring
  · have := (source_recruitment_gain_conditional_probability P μ Z hZ hl hi).2 ⟨n - 1, hlt⟩
    simp only [show n - 1 + 1 = n by omega] at this
    exact this.symm

/-- Lines 1132–1136: a.s. `{A_n=1} = {R_n=1, R_{n+1}≠1,…,R_N≠1}`; `ℙ(R_j ≠ 1) = (j-1)/j`;
`∏_{j=n+1}^N (j-1)/j = n/N`; the future survival has probability `n/N`, independently of
`𝓕_n`; hence the conditional probability is `0` off `{R_n=1}` and `n/N` on it. -/
theorem source_recruitment_best_event_factorization :
    (∀ᵐ ω ∂P, ∀ k : Fin N, recruitmentAbsoluteRankZero Z k ω = 0 ↔
      recruitmentRelativeRankZero Z k ω = 0 ∧ ∀ j : Fin N, k < j → recruitmentRelativeRankZero Z j ω ≠ 0) ∧
    (∀ j : Fin N, P.real {ω | recruitmentRelativeRank Z j ω ≠ 0} = (j.val : ℝ) / (j.val + 1)) ∧
    (∀ n, 1 ≤ n → n ≤ N → ∏ j ∈ Finset.Ico (n + 1) (N + 1), ((j : ℝ) - 1) / j = (n : ℝ) / N) ∧
    (∀ k : Fin N, P.real (recruitmentFutureSurvival Z k.val) = (k.val + 1 : ℝ) / N) ∧
    (∀ k : Fin N, P[(recruitmentFutureSurvival Z k.val).indicator (fun _ => (1 : ℝ)) |
        recruitmentRankFiltration Z hZ k.val] =ᵐ[P] fun _ => (k.val + 1 : ℝ) / N) ∧
    (∀ k : Fin N, ∀ ω, recruitmentRelativeRank Z k ω ≠ 0 →
      P[{ω | recruitmentAbsoluteRankZero Z k ω = 0}.indicator (fun _ => (1 : ℝ)) |
        recruitmentRankFiltration Z hZ k.val] ω = 0) ∧
    (∀ k : Fin N, ∀ ω, recruitmentRelativeRank Z k ω = 0 →
      P[{ω | recruitmentAbsoluteRankZero Z k ω = 0}.indicator (fun _ => (1 : ℝ)) |
        recruitmentRankFiltration Z hZ k.val] ω = (k.val + 1 : ℝ) / N) := by
  refine ⟨?_, recruitment_nonrecord_probability P μ Z hZ hl hi,
    fun n hn hnN => recruitment_telescoping_ratio n N hn hnN,
    fun k => recruitment_future_survival_probability P μ Z hZ hl hi k.val k.isLt,
    fun k => recruitment_future_survival_condExp P μ Z hZ hl hi k.val k.isLt, ?_, ?_⟩
  · filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hω k
    exact recruitment_best_record_future Z ω hω k
  · intro k ω h
    rw [recruitment_conditional_gain_pointwise P μ Z hZ hl hi k]
    simp [recruitmentGain, k.isLt, h]
  · intro k ω h
    rw [recruitment_conditional_gain_pointwise P μ Z hZ hl hi k]
    simp [recruitmentGain, k.isLt, h]

/-- Lines 1136–1144: the Snell recurrence of the recruitment problem:
`Y_N = 1_{R_N=1}` and `Y_n = max((n/N)1_{R_n=1}, 𝔼(Y_{n+1} ∣ 𝓕_n))`. -/
theorem source_recruitment_snell_recurrence (hN : 1 ≤ N) :
    let Y := snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N - 1)
    Y (N - 1) = (fun ω => {ω | recruitmentRelativeRank Z ⟨N - 1, by omega⟩ ω = 0}.indicator
      (fun _ => (1 : ℝ)) ω) ∧
    ∀ n (hn : n < N - 1), Y n = fun ω =>
      max (((n + 1 : ℝ) / N) * {ω | recruitmentRelativeRank Z ⟨n, by omega⟩ ω = 0}.indicator
        (fun _ => (1 : ℝ)) ω) (P[Y (n + 1) | recruitmentRankFiltration Z hZ n] ω) := by
  intro Y
  constructor
  · funext ω
    simp only [Y, snellBackwardValue_eq_after P _ (recruitmentGain Z) (N - 1) (N - 1) le_rfl,
      recruitmentGain, dite_eq_left (show N - 1 < N by omega)]
    have : ((N - 1 : ℕ) + 1 : ℝ) / N = 1 := by
      rw [div_eq_one_iff_eq (by exact_mod_cast (by omega : N ≠ 0))]
      exact_mod_cast (show N - 1 + 1 = N by omega)
    simp only [Nat.cast_sub hN, Nat.cast_one] at this ⊢
    rw [this, one_mul]
  · intro n hn
    simp only [Y]
    rw [snellBackwardValue_eq_before P _ (recruitmentGain Z) (N - 1) n hn]
    funext ω
    simp only [recruitmentGain, dite_eq_left (show n < N by omega)]

/-- Lines 1145–1155: the continuation values `c_n = 𝔼(Y_{n+1} ∣ 𝓕_n)` are deterministic,
`c_{n-1} = 𝔼(Y_n)`, they decrease, it is optimal to stop at `n` exactly at a record with
`n/N ≥ c_n` (before the horizon), and this happens from a deterministic threshold on. -/
theorem source_recruitment_continuation_threshold (hN : 3 ≤ N) :
    let Y := snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N - 1)
    (∀ n, n + 1 < N → P[Y (n + 1) | recruitmentRankFiltration Z hZ n] =
      fun _ => recruitmentContinuation N (n + 1)) ∧
    (∀ n, n < N → ∫ ω, Y n ω ∂P = recruitmentContinuation N n) ∧
    Antitone (recruitmentContinuation N) ∧
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ N ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N → ((n : ℝ) / N ≥ recruitmentContinuation N n ↔ m ≤ n)) ∧
      ∀ n (hn : n < N - 1), ∀ ω, (Y n ω = recruitmentGain Z n ω ↔
        m ≤ n + 1 ∧ recruitmentRelativeRank Z ⟨n, by omega⟩ ω = 0) := by
  intro Y
  have hY : ∀ n, n < N → Y n = recruitmentExplicitSnell Z n := fun n hn =>
    recruitment_actual_Snell_envelope P μ Z hZ hl hi n hn
  obtain ⟨m, hm, hmN, hth⟩ := recruitment_threshold_exists N hN
  refine ⟨fun n hn => ?_, fun n hn => ?_, recruitmentContinuation_antitone N, m, hm, hmN, hth,
    fun n hn ω => recruitment_Snell_contact_before_terminal P μ Z hZ hl hi m n hth hn ω⟩
  · rw [hY (n + 1) hn]; exact recruitmentExplicitSnell_condExp P μ Z hZ hl hi n hn
  · rw [hY n hn, recruitmentExplicitSnell, dite_eq_left hn,
      recruitmentRankSnellValue_integral P μ Z hZ hl hi ⟨n, hn⟩ _
        (recruitmentContinuation_nonnegative N (n + 1)),
      recruitmentContinuation_eq_before N n hn]

/-- Lines 1157–1164: every threshold rule `T_m` (`2 ≤ m ≤ N`) is a stopping time equal to
`N ∧ inf{m ≤ n ≤ N : R_n = 1}`, and its success probability is computed by the displayed chain
ending with `g_N(m)`. -/
theorem source_recruitment_threshold_rule (m : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    (∀ n, MeasurableSet[recruitmentRankFiltration Z hZ n]
      {ω | recruitmentThresholdStop Z m ω ≤ n}) ∧
    (∀ ω, ((recruitmentThresholdStop Z m ω + 1 : ℕ) : WithTop ℕ) =
      min (N : WithTop ℕ) (sInf (recruitmentRecordArrivalTimes Z m ω))) ∧
    P.real (recruitmentSuccessEvent Z (recruitmentThresholdStop Z m)) =
      ∑ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k) ∧
    (∑ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k)) =
      ∑ k ∈ Finset.Ico (m - 1) N, (1 / (N : ℝ)) * ∏ j ∈ Finset.Ico m (k + 1), ((j : ℝ) - 1) / j ∧
    (∑ k ∈ Finset.Ico (m - 1) N, (1 / (N : ℝ)) * ∏ j ∈ Finset.Ico m (k + 1), ((j : ℝ) - 1) / j) =
      recruitmentSuccessFormula N m :=
  ⟨recruitmentThresholdStop_isStoppingTime Z hZ m,
    recruitment_threshold_stop_infimum Z m (by omega),
    source_recruitment_threshold_success P μ Z hZ hl hi m hm hmN⟩

/-- Lines 1165–1171: `{A_n = 1}` is independent of the earlier ranks with probability `1/N`;
the threshold `1` rule (stop at once) succeeds with probability `1/N`, while
`g_N(2) = (1/N)∑_{j=1}^{N-1} 1/j ≥ 1/N`; an optimal threshold maximizing `g_N` over
`{2,…,N}` exists, and the threshold of the theorem is one. -/
theorem source_recruitment_threshold_choice (hN : 3 ≤ N) :
    (∀ k : Fin N, P.real {ω | recruitmentAbsoluteRankZero Z k ω = 0} = 1 / N) ∧
    (∀ a k, 1 ≤ a → a ≤ k → ∀ hk : k < N, P.real (recruitmentThresholdTerm Z a k) =
      P.real {ω | recruitmentAbsoluteRankZero Z ⟨k, hk⟩ ω = 0} *
        P.real (recruitmentNoRecordBetween Z a k)) ∧
    recruitmentThresholdStop Z 1 = (fun _ => 0) ∧
    P.real (recruitmentSuccessEvent Z (recruitmentThresholdStop Z 1)) = 1 / N ∧
    recruitmentSuccessFormula N 2 = 1 / N * ∑ j ∈ Finset.Ico 1 N, (1 : ℝ) / j ∧
    1 / (N : ℝ) ≤ recruitmentSuccessFormula N 2 ∧
    (∃ m ∈ Finset.Icc 2 N, ∀ m' ∈ Finset.Icc 2 N,
      recruitmentSuccessFormula N m' ≤ recruitmentSuccessFormula N m) ∧
    ∃ m, 2 ≤ m ∧ m ≤ N ∧
      snellFirstContactTime P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N - 1) =
        recruitmentThresholdStop Z m ∧
      ∀ m' ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m' ≤ recruitmentSuccessFormula N m := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hT1 : recruitmentThresholdStop Z 1 = fun _ => 0 := by
    funext ω
    apply Nat.le_zero.mp
    apply Nat.find_min'
    refine Or.inr ⟨by omega, le_rfl, ?_⟩
    rw [recruitmentRelativeRank_eq_zero_iff]
    exact source_recruitment_first_rank Z _ rfl ω
  have hbest := recruitment_best_probability P μ Z hZ hl hi
  have hg2 : recruitmentSuccessFormula N 2 = 1 / N * ∑ j ∈ Finset.Ico 1 N, (1 : ℝ) / j := by
    rw [recruitmentSuccessFormula, ← recruitment_harmonic_reindex N 2 le_rfl]
    norm_num
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image (Finset.Icc 2 N) (recruitmentSuccessFormula N)
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨_, m, hm, hmN, hTm, -, -, hstop, hval, hopt⟩ :=
    recruitment_full_source_theorem P μ Z hZ hl hi hN
  refine ⟨hbest, fun a k ha hak hk =>
      (recruitment_threshold_term_probability P μ Z hZ hl hi a k ha hak hk).1, hT1, ?_, hg2, ?_,
    ⟨M, hM, hMmax⟩, m, hm, hmN, hTm, fun m' hm' => ?_⟩
  · have : recruitmentSuccessEvent Z (recruitmentThresholdStop Z 1) =
        {ω | recruitmentAbsoluteRankZero Z ⟨0, by omega⟩ ω = 0} := by
      ext ω
      simp only [recruitmentSuccessEvent, hT1, mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj, h⟩
        have : j = ⟨0, by omega⟩ := Fin.ext hj.symm
        rw [this] at h; exact h
      · intro h; exact ⟨⟨0, by omega⟩, rfl, h⟩
    rw [this, hbest]
  · rw [hg2]
    have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.Ico 1 N, (1 : ℝ) / j := by
      have := Finset.single_le_sum (f := fun j : ℕ => (1 : ℝ) / j)
        (fun j _ => by positivity) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Finset.Ico 1 N)
      simpa using this
    have : (0 : ℝ) ≤ 1 / N := by positivity
    nlinarith
  · simp only [Finset.mem_Icc] at hm'
    rw [← hval, ← source_recruitment_threshold_success P μ Z hZ hl hi m' hm'.1 hm'.2 |>.1.trans
      ((source_recruitment_threshold_success P μ Z hZ hl hi m' hm'.1 hm'.2).2.1.trans
        (source_recruitment_threshold_success P μ Z hZ hl hi m' hm'.1 hm'.2).2.2)]
    exact hopt _ (recruitmentThresholdStop_isStoppingTime Z hZ m') (fun ω => by
      have : recruitmentThresholdStop Z m' ω ≤ N - 1 := Nat.find_min' _ (Or.inl rfl)
      omega)

/-- Lines 1165–1166, literal form.  For a candidate `k` (source `n = k+1`) and any `a ≤ k`
(source `m = a+1`, so `1 ≤ m ≤ n ≤ N`): `{A_n = 1}` coincides a.s. with an event of
`σ(R_n,…,R_N)` ("dépend de `R_n,…,R_N`"), and it is independent of the σ-algebra
`σ(R_m,…,R_{n-1})`. -/
theorem source_recruitment_best_independent_of_past (k : Fin N) (a : ℕ) (hak : a ≤ k.val) :
    (∃ E : Set Ω, MeasurableSet[recruitmentRankAlgebraFrom Z k.val] E ∧
      {ω | recruitmentAbsoluteRankZero Z k ω = 0} =ᵐ[P] E) ∧
    Indep (MeasurableSpace.generateFrom {{ω | recruitmentAbsoluteRankZero Z k ω = 0}})
      (recruitmentRankAlgebraBetween Z a k.val) P := by
  classical
  have hGj : ∀ j : Fin N, k.val ≤ j.val →
      Measurable[recruitmentRankAlgebraFrom Z k.val] (recruitmentRelativeRank Z j) := fun j hj =>
    (comap_measurable _).mono (le_iSup_of_le j (le_iSup_of_le hj le_rfl)) le_rfl
  have hE : MeasurableSet[recruitmentRankAlgebraFrom Z k.val]
      ({ω | recruitmentRelativeRank Z k ω = 0} ∩ recruitmentFutureSurvival Z k.val) := by
    refine MeasurableSet.inter (hGj k le_rfl (measurableSet_singleton 0)) ?_
    refine MeasurableSet.iInter fun j => ?_
    split_ifs with h
    · exact (hGj j h.le (measurableSet_singleton 0)).compl
    · exact @MeasurableSet.univ Ω (recruitmentRankAlgebraFrom Z k.val)
  have hAE : {ω | recruitmentAbsoluteRankZero Z k ω = 0} =ᵐ[P]
      ({ω | recruitmentRelativeRank Z k ω = 0} ∩ recruitmentFutureSurvival Z k.val) := by
    filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hinj
    have hb := recruitment_best_record_future Z ω hinj k
    simp only [recruitmentFutureSurvival, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    rw [hb, recruitmentRelativeRank_eq_zero_iff]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    by_cases h : k.val < j.val
    · simp only [h, ite_true, mem_ofPred_eq, Ne, recruitmentRelativeRank_eq_zero_iff]
      exact ⟨fun H => H (Fin.lt_def.mpr h), fun H _ => H⟩
    · simp only [h, ite_false, mem_univ, iff_true]
      intro hkj; exact absurd (Fin.lt_def.mp hkj) h
  have hle : ∀ j : Fin N, MeasurableSpace.comap (recruitmentRelativeRank Z j) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := fun j =>
    (recruitmentRelativeRank_measurable Z hZ j).comap_le
  have hGP : Indep (recruitmentRankAlgebraFrom Z k.val) (recruitmentRankAlgebraBetween Z a k.val) P :=
    indep_iSup_of_disjoint hle (recruitment_relative_rank_independent P μ Z hZ hl hi)
      (S := {j : Fin N | k.val ≤ j.val}) (T := {l : Fin N | a ≤ l.val ∧ l.val < k.val})
      (Set.disjoint_left.mpr fun j h1 h2 => by
        simp only [mem_ofPred_eq] at h1 h2; omega)
  have hPastle : recruitmentRankAlgebraBetween Z a k.val ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup_le fun l => iSup_le fun _ => hle l
  refine ⟨⟨_, hE, hAE⟩, ?_⟩
  have hA : MeasurableSet {ω | recruitmentAbsoluteRankZero Z k ω = 0} :=
    measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ k) measurable_const
  have h := IndepSets.indep' (μ := P) (p1 := {{ω | recruitmentAbsoluteRankZero Z k ω = 0}})
    (p2 := {t | MeasurableSet[recruitmentRankAlgebraBetween Z a k.val] t})
    (fun s hs => by rw [mem_singleton_iff.mp hs]; exact hA) (fun s hs => hPastle s hs)
    (IsPiSystem.singleton _)
    (@MeasurableSpace.isPiSystem_measurableSet Ω (recruitmentRankAlgebraBetween Z a k.val)) ?_
  · rwa [@MeasurableSpace.generateFrom_measurableSet Ω (recruitmentRankAlgebraBetween Z a k.val)] at h
  · rw [IndepSets_iff]
    intro t1 t2 ht1 ht2
    rw [mem_singleton_iff.mp ht1]
    rw [measure_congr (hAE.inter (Filter.EventuallyEqSet.refl _ t2)), measure_congr hAE]
    exact (Indep_iff _ _ P).mp hGP _ t2 hE ht2

end ProSto.Martingales
