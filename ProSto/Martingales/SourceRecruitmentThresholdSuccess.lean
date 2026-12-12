import ProSto.Martingales.SourceRecruitmentExample
import ProSto.Martingales.RecruitmentFutureSurvival
import ProSto.Martingales.RecruitmentTelescopingProducts

/-! Success probability of every threshold rule `T_m`, `2 ≤ m ≤ N`, in the recruitment
problem (ch-martingales.tex lines 1157–1171), on the original iid atomless-score model.
Zero-based conventions as in `SourceRecruitmentExample`: candidate `k : ℕ`, `k < N`, is the
source arrival `k+1`, and `a = m-1` is the zero-based threshold. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators
noncomputable section
namespace ProSto.Martingales

section Events
variable {Ω : Type*} {N : ℕ}

/-- No record among the zero-based candidates `a ≤ l < k` (source `R_{a+1},…,R_k ≠ 1`). -/
def recruitmentNoRecordBetween (Z : Fin N → Ω → ℝ) (a k : ℕ) : Set Ω :=
  {ω | ∀ l : Fin N, a ≤ l.val → l.val < k → recruitmentRelativeRank Z l ω ≠ 0}

/-- Candidate `k` is the best of all, and no record occurred in `[a, k)`. -/
def recruitmentThresholdTerm (Z : Fin N → Ω → ℝ) (a k : ℕ) : Set Ω :=
  {ω | ∃ h : k < N, recruitmentAbsoluteRankZero Z ⟨k, h⟩ ω = 0} ∩
    recruitmentNoRecordBetween Z a k

theorem recruitmentRelativeRank_eq_zero_iff (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) :
    recruitmentRelativeRank Z i ω = 0 ↔ recruitmentRelativeRankZero Z i ω = 0 := by
  simp [recruitmentRelativeRank, Fin.ext_iff]

theorem recruitment_best_is_record (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω)
    (h : recruitmentAbsoluteRankZero Z i ω = 0) : recruitmentRelativeRank Z i ω = 0 := by
  rw [recruitmentRelativeRank_eq_zero_iff]
  have := source_recruitment_relative_le_absolute Z i ω
  omega

/-- Pointwise decomposition of the success event of `T_m` (first equality of 1159–1164). -/
theorem recruitment_threshold_success_decomposition (Z : Fin N → Ω → ℝ) (m : ℕ)
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    recruitmentSuccessEvent Z (recruitmentThresholdStop Z m) =
      ⋃ k ∈ Finset.Ico (m - 1) N, recruitmentThresholdTerm Z (m - 1) k := by
  classical
  ext ω
  simp only [recruitmentSuccessEvent, mem_ofPred_eq, mem_iUnion, Finset.mem_Ico, exists_prop,
    recruitmentThresholdTerm, recruitmentNoRecordBetween, mem_inter_iff]
  have hex : ∃ n, recruitmentThresholdContact Z m n ω := ⟨N - 1, Or.inl rfl⟩
  constructor
  · rintro ⟨j, hj, hA⟩
    have hc : recruitmentThresholdContact Z m j.val ω := by
      have := Nat.find_spec hex
      unfold recruitmentThresholdStop at hj
      rw [hj] at this; exact this
    have hmj : m - 1 ≤ j.val := by
      rcases hc with h | ⟨_, h, _⟩ <;> omega
    refine ⟨j.val, ⟨hmj, j.isLt⟩, ⟨j.isLt, by simpa using hA⟩, fun l hl hlj => ?_⟩
    intro hR
    have hmin : ¬ recruitmentThresholdContact Z m l.val ω := by
      have := Nat.find_min hex (m := l.val) (by
        unfold recruitmentThresholdStop at hj; rw [hj]; exact hlj)
      exact this
    exact hmin (Or.inr ⟨l.isLt, by omega, hR⟩)
  · rintro ⟨k, ⟨hk1, hk2⟩, ⟨hkN, hA⟩, hno⟩
    refine ⟨⟨k, hkN⟩, ?_, hA⟩
    have hR := recruitment_best_is_record Z ⟨k, hkN⟩ ω hA
    have hck : recruitmentThresholdContact Z m k ω := Or.inr ⟨hkN, by omega, hR⟩
    apply le_antisymm
    · exact Nat.find_min' hex hck
    · by_contra hlt
      push Not at hlt
      have hs := Nat.find_spec hex
      change recruitmentThresholdContact Z m (recruitmentThresholdStop Z m ω) ω at hs
      rcases hs with h | ⟨ht, h1, h2⟩
      · omega
      · exact hno ⟨_, ht⟩ (by simp only; omega) hlt h2

theorem recruitment_threshold_terms_disjoint (Z : Fin N → Ω → ℝ) (a : ℕ) :
    PairwiseDisjoint (↑(Finset.Ico a N) : Set ℕ) (recruitmentThresholdTerm Z a) := by
  intro k hk k' hk' hne
  simp only [Finset.coe_Ico, mem_Ico] at hk hk'
  rw [Function.onFun, disjoint_left]
  rintro ω ⟨⟨hkN, hA⟩, hno⟩ ⟨⟨hkN', hA'⟩, hno'⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact hno' ⟨k, hkN⟩ hk.1 h (recruitment_best_is_record Z _ ω hA)
  · exact hno ⟨k', hkN'⟩ hk'.1 h (recruitment_best_is_record Z _ ω hA')

end Events

/-- `T_m` is a stopping time of the rank filtration, for every threshold `m`. -/
theorem recruitmentThresholdStop_isStoppingTime {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (m : ℕ) (n : ℕ) :
    MeasurableSet[recruitmentRankFiltration Z hZ n] {ω | recruitmentThresholdStop Z m ω ≤ n} := by
  classical
  have he : {ω | recruitmentThresholdStop Z m ω ≤ n} =
      {_ω | N - 1 ≤ n} ∪ ⋃ j : Fin N, ⋃ (_ : j.val ≤ n ∧ m ≤ j.val + 1),
        (recruitmentRelativeRank Z j) ⁻¹' {0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_iUnion, mem_preimage, mem_singleton_iff,
      exists_prop]
    unfold recruitmentThresholdStop
    rw [Nat.find_le_iff]
    constructor
    · rintro ⟨k, hk, h | ⟨hkN, h1, h2⟩⟩
      · left; omega
      · right; exact ⟨⟨k, hkN⟩, ⟨hk, h1⟩, h2⟩
    · rintro (h | ⟨j, ⟨hj, h1⟩, h2⟩)
      · exact ⟨N - 1, h, Or.inl rfl⟩
      · exact ⟨j.val, hj, Or.inr ⟨j.isLt, h1, h2⟩⟩
  rw [he]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun h => ?_)
  exact recruitment_rank_measurable_past Z hZ j n h.1 (measurableSet_singleton _)

/-- Telescoping: `∏_{j=a+1}^{k} (j-1)/j = a/k`. -/
theorem recruitment_telescoping_ratio (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) :
    ∏ j ∈ Finset.Ico (a + 1) (k + 1), ((j : ℝ) - 1) / j = (a : ℝ) / k := by
  induction k, hak using Nat.le_induction with
  | base =>
    have : (a : ℝ) ≠ 0 := by positivity
    simp [this]
  | succ k hak ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ih]
    have hk : (k : ℝ) ≠ 0 := by have : 1 ≤ k := by omega
                                exact_mod_cast (by omega : k ≠ 0)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

section Products
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
  (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
  (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
  (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
include hZ hl hi

/-- Probability of a box event in the independent relative ranks. -/
theorem recruitment_rank_box (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    P.real (⋂ j : Fin N, if p j.val then {ω | recruitmentRelativeRank Z j ω = 0}
      else if q j.val then {ω | recruitmentRelativeRank Z j ω ≠ 0} else univ) =
      ∏ j ∈ Finset.range N, (if p j then 1 / ((j : ℝ) + 1)
        else if q j then (j : ℝ) / (j + 1) else 1) := by
  classical
  have hh := (recruitment_relative_rank_independent P μ Z hZ hl hi).meas_iInter
    (s := fun j => if p j.val then {ω | recruitmentRelativeRank Z j ω = 0}
      else if q j.val then {ω | recruitmentRelativeRank Z j ω ≠ 0} else univ)
    (fun j => by
      split_ifs
      · exact measurableSet_eq_fun (comap_measurable _) measurable_const
      · exact (measurableSet_eq_fun (comap_measurable _) measurable_const).compl
      · exact MeasurableSet.univ)
  have hr := congrArg ENNReal.toReal hh
  simp only [ENNReal.toReal_prod] at hr
  rw [measureReal_def, hr, ← Fin.prod_univ_eq_prod_range
    (fun j => if p j then 1 / ((j : ℝ) + 1) else if q j then (j : ℝ) / (j + 1) else 1)]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [← measureReal_def, recruitment_record_probability P μ Z hZ hl hi j]
  · rw [← measureReal_def]
    exact recruitment_nonrecord_probability P μ Z hZ hl hi j
  · simp

/-- `ℙ(A_k = 1) = 1/N` for every candidate. -/
theorem recruitment_best_probability (k : Fin N) :
    P.real {ω | recruitmentAbsoluteRankZero Z k ω = 0} = 1 / N := by
  classical
  have hA : MeasurableSet {ω | recruitmentAbsoluteRankZero Z k ω = 0} :=
    measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ k) measurable_const
  have hR : MeasurableSet {ω | recruitmentRelativeRank Z k ω = 0} :=
    measurableSet_eq_fun (recruitmentRelativeRank_measurable Z hZ k) measurable_const
  have h1 : P.real {ω | recruitmentAbsoluteRankZero Z k ω = 0} =
      ∫ ω, {ω | recruitmentAbsoluteRankZero Z k ω = 0}.indicator (fun _ => (1 : ℝ)) ω ∂P := by
    simp [integral_indicator hA]
  rw [h1, ← integral_condExp ((recruitmentRankFiltration Z hZ).le k.val),
    recruitment_conditional_gain_pointwise P μ Z hZ hl hi k]
  simp only [recruitmentGain, dite_eq_left k.isLt]
  rw [integral_const_mul, integral_indicator hR]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
  rw [recruitment_record_probability P μ Z hZ hl hi k]
  have hN : (N : ℝ) ≠ 0 := by have := k.isLt; exact_mod_cast (show N ≠ 0 by omega)
  field_simp

/-- `ℙ(no record in [a,k)) = a/k`, for `1 ≤ a ≤ k ≤ N`. -/
theorem recruitment_no_record_probability (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k) (hkN : k ≤ N) :
    P.real (recruitmentNoRecordBetween Z a k) = (a : ℝ) / k := by
  classical
  have he : recruitmentNoRecordBetween Z a k = ⋂ j : Fin N, if False then
      {ω | recruitmentRelativeRank Z j ω = 0} else if a ≤ j.val ∧ j.val < k then
      {ω | recruitmentRelativeRank Z j ω ≠ 0} else univ := by
    ext ω
    simp only [recruitmentNoRecordBetween, mem_ofPred_eq, mem_iInter, ite_false]
    refine forall_congr' fun j => ?_
    split_ifs with h
    · simp [h]
    · simp only [mem_univ, iff_true]; intro h1 h2; exact absurd ⟨h1, h2⟩ h
  rw [he, recruitment_rank_box P μ Z hZ hl hi (fun _ => False) (fun j => a ≤ j ∧ j < k)]
  simp only [ite_false]
  rw [← Finset.prod_range_mul_prod_Ico _ hkN]
  have h2 : ∏ j ∈ Finset.Ico k N, (if a ≤ j ∧ j < k then (j : ℝ) / (j + 1) else 1) = 1 :=
    Finset.prod_eq_one fun j hj => by
      simp only [Finset.mem_Ico] at hj; rw [ite_eq_right (by omega)]
  rw [h2, mul_one, ← recruitment_survival_product a k (by omega) hak]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  simp only [hj, and_true]

/-- Second equality of 1159–1164, with the independence of `{A_k=1}` from the earlier ranks
(lines 1165–1167): `ℙ(A_k=1, no record in [a,k)) = ℙ(A_k=1) ℙ(no record) = a/(Nk)`. -/
theorem recruitment_threshold_term_probability (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ k)
    (hkN : k < N) :
    P.real (recruitmentThresholdTerm Z a k) =
      P.real {ω | recruitmentAbsoluteRankZero Z ⟨k, hkN⟩ ω = 0} *
        P.real (recruitmentNoRecordBetween Z a k) ∧
    P.real (recruitmentThresholdTerm Z a k) = (a : ℝ) / (N * k) := by
  classical
  have hbox : recruitmentThresholdTerm Z a k =ᵐ[P] ⋂ j : Fin N, if j.val = k then
      {ω | recruitmentRelativeRank Z j ω = 0} else if (a ≤ j.val ∧ j.val < k) ∨ k < j.val then
      {ω | recruitmentRelativeRank Z j ω ≠ 0} else univ := by
    filter_upwards [recruitment_iid_no_ties_ae P μ Z hZ hl hi] with ω hinj
    have hb := recruitment_best_record_future Z ω hinj ⟨k, hkN⟩
    simp only [recruitmentThresholdTerm, recruitmentNoRecordBetween, mem_inter_iff,
      mem_ofPred_eq, mem_iInter]
    constructor
    · rintro ⟨⟨_, hA⟩, hno⟩ j
      obtain ⟨hr, hf⟩ := hb.mp hA
      split_ifs with h1 h2
      · have : j = ⟨k, hkN⟩ := Fin.ext h1
        subst this; exact (recruitmentRelativeRank_eq_zero_iff Z _ ω).mpr hr
      · rcases h2 with h2 | h2
        · exact hno j h2.1 h2.2
        · intro h
          exact hf j (show (⟨k, hkN⟩ : Fin N) < j from Fin.lt_def.mpr h2)
            ((recruitmentRelativeRank_eq_zero_iff Z _ ω).mp h)
      · trivial
    · intro h
      have hk := h ⟨k, hkN⟩
      rw [ite_eq_left rfl] at hk
      refine ⟨⟨hkN, hb.mpr ⟨(recruitmentRelativeRank_eq_zero_iff Z _ ω).mp hk, fun j hj => ?_⟩⟩,
        fun l hl1 hl2 => ?_⟩
      · have hj' : k < j.val := hj
        have := h j
        rw [ite_eq_right (by omega), ite_eq_left (Or.inr hj')] at this
        exact fun h0 => this ((recruitmentRelativeRank_eq_zero_iff Z _ ω).mpr h0)
      · have := h l
        rw [ite_eq_right (by omega), ite_eq_left (Or.inl ⟨hl1, hl2⟩)] at this
        exact this
  have hval : P.real (recruitmentThresholdTerm Z a k) = (a : ℝ) / (N * k) := by
    rw [measureReal_congr hbox, recruitment_rank_box P μ Z hZ hl hi (fun j => j = k)
      (fun j => (a ≤ j ∧ j < k) ∨ k < j)]
    have hkr : k ∈ Finset.range N := Finset.mem_range.mpr hkN
    let f : ℕ → ℝ := fun j => if j = k then 1 / ((j : ℝ) + 1)
      else if (a ≤ j ∧ j < k) ∨ k < j then (j : ℝ) / (j + 1) else 1
    let g : ℕ → ℝ := fun j => if a ≤ j then (j : ℝ) / (j + 1) else 1
    have hfg : ∀ j ∈ (Finset.range N).erase k, f j = g j := by
      intro j hj
      have hjk := Finset.ne_of_mem_erase hj
      simp only [f, g, ite_eq_right hjk]
      by_cases haj : a ≤ j
      · rw [ite_eq_left haj, ite_eq_left (by omega)]
      · rw [ite_eq_right haj, ite_eq_right (by omega)]
    have hf := (Finset.mul_prod_erase (Finset.range N) f hkr).symm
    have hg := (Finset.mul_prod_erase (Finset.range N) g hkr).symm
    rw [Finset.prod_congr rfl hfg] at hf
    have hG : ∏ j ∈ Finset.range N, g j = (a : ℝ) / N :=
      recruitment_survival_product a N (by omega) (by omega)
    change ∏ j ∈ Finset.range N, f j = _
    rw [hf]
    rw [hg] at hG
    set E := ∏ j ∈ (Finset.range N).erase k, g j with hEdef
    have hgk : g k = (k : ℝ) / (k + 1) := by simp only [g, ite_eq_left hak]
    have hfk : f k = 1 / ((k : ℝ) + 1) := by simp only [f, ite_eq_left rfl]
    rw [hgk] at hG
    rw [hfk]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hE : E = (a : ℝ) / N * ((k + 1) / k) := by
      rw [← hG]; field_simp
    rw [hE]; field_simp
  refine ⟨?_, hval⟩
  rw [hval, recruitment_best_probability P μ Z hZ hl hi,
    recruitment_no_record_probability P μ Z hZ hl hi a k ha hak hkN.le]
  field_simp

/-- Lines 1157–1164: for every threshold `2 ≤ m ≤ N`, the success probability of
`T_m = N ∧ inf{m ≤ n ≤ N : R_n = 1}` is
`∑_{n=m}^N ℙ(A_n=1, R_m≠1,…,R_{n-1}≠1) = ∑_{n=m}^N (1/N)∏_{j=m}^{n-1}(j-1)/j
 = (m-1)/N ∑_{n=m}^N 1/(n-1) = g_N(m)`. -/
theorem source_recruitment_threshold_success (m : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    P.real (recruitmentSuccessEvent Z (recruitmentThresholdStop Z m)) =
      ∑ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k) ∧
    (∑ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k)) =
      ∑ k ∈ Finset.Ico (m - 1) N, (1 / (N : ℝ)) * ∏ j ∈ Finset.Ico m (k + 1), ((j : ℝ) - 1) / j ∧
    (∑ k ∈ Finset.Ico (m - 1) N, (1 / (N : ℝ)) * ∏ j ∈ Finset.Ico m (k + 1), ((j : ℝ) - 1) / j) =
      recruitmentSuccessFormula N m := by
  classical
  have hmeas : ∀ k ∈ Finset.Ico (m - 1) N, MeasurableSet (recruitmentThresholdTerm Z (m - 1) k) := by
    intro k _
    refine MeasurableSet.inter ?_ ?_
    · by_cases hk : k < N
      · have : {ω | ∃ h : k < N, recruitmentAbsoluteRankZero Z ⟨k, h⟩ ω = 0} =
            {ω | recruitmentAbsoluteRankZero Z ⟨k, hk⟩ ω = 0} := by
          ext ω; simp [hk]
        rw [this]
        exact measurableSet_eq_fun (recruitmentAbsoluteRankZero_measurable Z hZ _) measurable_const
      · have : {ω | ∃ h : k < N, recruitmentAbsoluteRankZero Z ⟨k, h⟩ ω = 0} = ∅ := by
          ext ω; simp [hk]
        rw [this]; exact MeasurableSet.empty
    · have : recruitmentNoRecordBetween Z (m - 1) k = ⋂ l : Fin N, ⋂ (_ : m - 1 ≤ l.val ∧ l.val < k),
          {ω | recruitmentRelativeRank Z l ω ≠ 0} := by
        ext ω; simp [recruitmentNoRecordBetween]
      rw [this]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        (measurableSet_eq_fun (recruitmentRelativeRank_measurable Z hZ l) measurable_const).compl
  have hterm : ∀ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k) =
      (1 / (N : ℝ)) * ∏ j ∈ Finset.Ico m (k + 1), ((j : ℝ) - 1) / j := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [(recruitment_threshold_term_probability P μ Z hZ hl hi (m - 1) k (by omega) hk.1 hk.2).2]
    have := recruitment_telescoping_ratio (m - 1) k (by omega) hk.1
    rw [show m - 1 + 1 = m by omega] at this
    rw [this]
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  refine ⟨?_, Finset.sum_congr rfl hterm, ?_⟩
  · rw [recruitment_threshold_success_decomposition Z m (by omega) hmN]
    exact measureReal_biUnion_finset (recruitment_threshold_terms_disjoint Z (m - 1)) hmeas
  · rw [← Finset.sum_congr rfl hterm]
    have h2 : ∀ k ∈ Finset.Ico (m - 1) N, P.real (recruitmentThresholdTerm Z (m - 1) k) =
        ((m - 1 : ℕ) : ℝ) / N * (1 / (k : ℝ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [(recruitment_threshold_term_probability P μ Z hZ hl hi (m - 1) k (by omega) hk.1 hk.2).2]
      field_simp
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, recruitment_harmonic_reindex N m hm,
      recruitmentSuccessFormula]

end Products

end ProSto.Martingales
