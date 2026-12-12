import ProSto.Martingales.SourceExam2425ReinforcementModel

/-! Problem « Renforcement », part 2 (linear reinforcement, `r(x) = 1 + x`),
`examen-prosto-2024-2025.tex` lines 392–410, and its solution, lines 756–776:
a Pólya urn in disguise (solution line 741). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval

noncomputable section

namespace ProSto.Martingales

/-- Linear reinforcement `r(x) = 1 + x`. -/
abbrev reinfLin : ℝ → ℝ := fun x => 1 + x

theorem reinfLin_measurable : Measurable reinfLin := measurable_const.add measurable_id

theorem reinfSα_le (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) : reinfSα p n ≤ n := by
  have := (reinfS_zero_and_sum p n).2.2; omega

/-- Question 2(a) (lines 394–395), solution line 759 (induction on `n`):
`A_n = 1 + S_n(α)` and `B_n = 1 + S_n(β)`. -/
theorem source_exam2425_reinforcement_linear_weights (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath reinfLin x0 u n).2 =
      (1 + (reinfSα (reinfPath reinfLin x0 u) n : ℝ), 1 + (reinfSβ (reinfPath reinfLin x0 u) n : ℝ)) := by
  induction n with
  | zero => simp [reinfPath, reinfSα, reinfSβ]
  | succ n ih =>
    rw [reinfPath_succ_snd, ih, reinfSα_succ, reinfSβ_succ]
    cases h : (reinfPath reinfLin x0 u (n + 1)).1 <;> simp <;> ring

theorem reinf_linear_total (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    1 + (reinfSα (reinfPath reinfLin x0 u) n : ℝ) + (1 + (reinfSβ (reinfPath reinfLin x0 u) n : ℝ)) =
      n + 2 := by
  have h := (reinfS_zero_and_sum (reinfPath reinfLin x0 u) n).2.2
  have h' : (reinfSα (reinfPath reinfLin x0 u) n : ℝ) + reinfSβ (reinfPath reinfLin x0 u) n = n := by
    exact_mod_cast h
  linarith

/-- The proportion `M_n = (1 + S_n(α))/(n+2) = A_n/(A_n+B_n)`. -/
def reinfLinM (x0 : Bool) (u : ℕ → I) (n : ℕ) : ℝ :=
  (1 + (reinfSα (reinfPath reinfLin x0 u) n : ℝ)) / (n + 2)

theorem reinfLinM_mem (x0 : Bool) (u : ℕ → I) (n : ℕ) : reinfLinM x0 u n ∈ Icc (0 : ℝ) 1 := by
  unfold reinfLinM
  have h : (reinfSα (reinfPath reinfLin x0 u) n : ℝ) ≤ n := by exact_mod_cast reinfSα_le _ n
  constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith

theorem reinf_linear_choice (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath reinfLin x0 u (n + 1)).1 = decide ((u (n + 1) : ℝ) ≤ reinfLinM x0 u n) := by
  rw [reinfPath_succ_fst, source_exam2425_reinforcement_linear_weights, reinf_linear_total]; rfl

theorem reinf_linear_Sα_succ (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfSα (reinfPath reinfLin x0 u) (n + 1) : ℝ) =
      reinfSα (reinfPath reinfLin x0 u) n + if (u (n + 1) : ℝ) ≤ reinfLinM x0 u n then 1 else 0 := by
  rw [reinfSα_succ, reinf_linear_choice]
  by_cases h : (u (n + 1) : ℝ) ≤ reinfLinM x0 u n <;> simp [h]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Martingale

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)

omit [IsProbabilityMeasure P] in
include hU in
theorem reinfLinM_adapted (x0 : Bool) (n : ℕ) :
    Measurable[reinfFiltration U hU n] (fun ω => reinfLinM x0 (fun k => U k ω) n) := by
  unfold reinfLinM
  exact (measurable_const.add ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
    (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n))).div_const _

omit [IsProbabilityMeasure P] in
include hU in
theorem reinfLinM_measurable (x0 : Bool) (n : ℕ) :
    Measurable (fun ω => reinfLinM x0 (fun k => U k ω) n) :=
  (reinfLinM_adapted U hU x0 n).mono ((reinfFiltration U hU).le n) le_rfl

include hU in
theorem reinfLinM_integrable (x0 : Bool) (n : ℕ) :
    Integrable (fun ω => reinfLinM x0 (fun k => U k ω) n) P :=
  (integrable_const (1 : ℝ)).mono' (reinfLinM_measurable U hU x0 n).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (reinfLinM_mem x0 _ n).1]; exact (reinfLinM_mem x0 _ n).2)

include hU hind hlaw in
/-- Question 2(b) (lines 396–397): `M_n = (1+S_n(α))/(n+2)` is a martingale
for the canonical filtration of `U`. -/
theorem source_exam2425_reinforcement_linear_martingale (x0 : Bool) :
    Martingale (fun n ω => reinfLinM x0 (fun k => U k ω) n) (reinfFiltration U hU) P := by
  set ℱ := reinfFiltration U hU
  set M := fun n ω => reinfLinM x0 (fun k => U k ω) n
  refine martingale_nat (fun n => (reinfLinM_adapted U hU x0 n).stronglyMeasurable)
    (reinfLinM_integrable P U hU x0) fun n => ?_
  let ind : Ω → ℝ := fun ω => if (U (n + 1) ω : ℝ) ≤ M n ω then 1 else 0
  have hind_int : Integrable ind P := by
    have hs : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ M n ω} :=
      measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
    have : ind = {ω | (U (n + 1) ω : ℝ) ≤ M n ω}.indicator (fun _ => 1) := by
      funext ω; simp [ind, Set.indicator_apply]
    rw [this]; exact (integrable_const 1).indicator hs
  have hsplit : M (n + 1) = (fun ω => ((n : ℝ) + 2) / (n + 3) * M n ω) + (1 / ((n : ℝ) + 3)) • ind := by
    funext ω
    simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, reinfLinM]
    rw [reinf_linear_Sα_succ]
    unfold reinfLinM
    push_cast
    field_simp
    ring
  have hfirst : Integrable (fun ω => ((n : ℝ) + 2) / (n + 3) * M n ω) P :=
    (reinfLinM_integrable P U hU x0 n).const_mul _
  have hK := reinf_condExp_indicator_le P U hU hind hlaw n (M n) (reinfLinM_adapted U hU x0 n)
    (fun ω => reinfLinM_mem x0 _ n)
  rw [hsplit]
  refine (EventuallyEq.trans ?_ (condExp_add hfirst (hind_int.smul _) _).symm)
  rw [condExp_of_stronglyMeasurable (ℱ.le n)
    (((reinfLinM_adapted U hU x0 n).const_mul _).stronglyMeasurable) hfirst]
  filter_upwards [condExp_smul (1 / ((n : ℝ) + 3)) ind (ℱ n), hK] with ω h1 h2
  rw [Pi.add_apply, h1, Pi.smul_apply, h2, smul_eq_mul]
  field_simp
  ring

include hU hind hlaw in
/-- Question 2(c) (lines 403–405) and solution lines 768–774: the martingale
takes values in `[0,1]`, converges almost surely to `M_∞` with values in
`[0,1]`, and the convergence also holds in `L^p` for every finite `p ≥ 1`
(in particular in `L^2`). -/
theorem source_exam2425_reinforcement_linear_convergence (x0 : Bool) :
    let M := fun n ω => reinfLinM x0 (fun k => U k ω) n
    let Minf := (reinfFiltration U hU).limitProcess M P
    (∀ n ω, M n ω ∈ Icc (0 : ℝ) 1) ∧ StronglyMeasurable Minf ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω)) ∧ Minf ω ∈ Icc (0 : ℝ) 1) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → Tendsto (fun n => eLpNorm (M n - Minf) p P) atTop (𝓝 0) := by
  intro M Minf
  have hmart := source_exam2425_reinforcement_linear_martingale P U hU hind hlaw x0
  have hbdd : ∀ n, eLpNorm (M n) 1 P ≤ 1 := fun n => by
    calc eLpNorm (M n) 1 P ≤ eLpNorm (fun _ => (1 : ℝ)) 1 P :=
          eLpNorm_mono (reinfLinM_measurable U hU x0 n).aestronglyMeasurable fun ω => by
            rw [Real.norm_of_nonneg (reinfLinM_mem x0 _ n).1, norm_one]; exact (reinfLinM_mem x0 _ n).2
      _ = 1 := by rw [eLpNorm_const _ one_ne_zero (NeZero.ne P)]; simp
  have hconv := hmart.submartingale.ae_tendsto_limitProcess
    ((iSup_le hbdd).trans_lt ENNReal.one_lt_top)
  have hMinf : StronglyMeasurable Minf :=
    (Filtration.stronglyMeasurable_limitProcess (𝓕 := reinfFiltration U hU)).mono
      (iSup_le fun n => (reinfFiltration U hU).le n)
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (Minf ω)) ∧ Minf ω ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hconv] with ω hω
    exact ⟨hω, isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n => reinfLinM_mem x0 _ n)⟩
  refine ⟨fun n ω => reinfLinM_mem x0 _ n, hMinf, hae, fun p hp hp' => ?_⟩
  have hMinf_memLp : MemLp Minf p P := by
    refine MemLp.of_bound hMinf.aestronglyMeasurable 1 ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg hω.2.1]; exact hω.2.2
  have hui : UnifIntegrable M p P := by
    refine (uniformIntegrable_of hp hp'
      (fun n => (reinfLinM_measurable U hU x0 n).aestronglyMeasurable) fun ε hε => ⟨2, fun n => ?_⟩).1
    have : {ω | (2 : NNReal) ≤ ‖M n ω‖₊}.indicator (M n) = 0 := by
      funext ω
      rw [Set.indicator_of_notMem]; · rfl
      simp only [mem_ofPred_eq, not_le]
      have h := reinfLinM_mem x0 (fun k => U k ω) n
      rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_of_nonneg h.1]
      push_cast; linarith [h.2]
    rw [this, eLpNorm_zero]; exact bot_le
  exact tendsto_Lp_finite_of_tendsto_ae hp hp'
    (fun n => (reinfLinM_measurable U hU x0 n).aestronglyMeasurable) hMinf_memLp hui
    (hconv.mono fun ω hω => hω)

end Martingale

theorem reinf_linear_Sα_succ_nat (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    reinfSα (reinfPath reinfLin x0 u) (n + 1) =
      reinfSα (reinfPath reinfLin x0 u) n + if (u (n + 1) : ℝ) ≤ reinfLinM x0 u n then 1 else 0 := by
  rw [reinfSα_succ, reinf_linear_choice]
  by_cases h : (u (n + 1) : ℝ) ≤ reinfLinM x0 u n <;> simp [h]

section Law

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)

include hU hind hlaw in
/-- One step of the urn: on `{S_n(α) = j}` the next passage is `α` with
probability `(1+j)/(n+2)`. -/
theorem reinf_linear_step_prob (x0 : Bool) (n j : ℕ) :
    P.real ({ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j} ∩
        {ω | (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}) =
      P.real {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j} * ((1 + j) / (n + 2)) ∧
    P.real ({ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j} ∩
        {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}) =
      P.real {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j} * (1 - (1 + j) / (n + 2)) := by
  set A := {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j}
  have hAF : MeasurableSet[reinfFiltration U hU n] A :=
    (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n) (measurableSet_singleton j)
  have hA : MeasurableSet A := (reinfFiltration U hU).le n _ hAF
  set B := {ω | (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}
  have hB : MeasurableSet B :=
    measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
  have h1 : P.real (A ∩ B) = P.real A * ((1 + j) / (n + 2)) := by
    have hm := reinf_measure_inter_le P U hU hind hlaw n _ (reinfLinM_adapted U hU x0 n)
      (fun ω => reinfLinM_mem x0 _ n) A hAF
    have hcongr : ∫⁻ ω in A, ENNReal.ofReal (reinfLinM x0 (fun k => U k ω) n) ∂P =
        ∫⁻ ω in A, ENNReal.ofReal ((1 + j) / (n + 2)) ∂P := by
      refine setLIntegral_congr_fun hA fun ω hω => ?_
      simp only [reinfLinM]; rw [show reinfSα _ n = j from hω]
    rw [hcongr, setLIntegral_const] at hm
    rw [measureReal_def, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      measureReal_def, mul_comm]
  refine ⟨h1, ?_⟩
  have h2 : A ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n} = A \ B := rfl
  have h3 := measureReal_inter_add_sdiff (μ := P) (s := A) hB
  rw [h2]; rw [h1] at h3; linarith

include hU hind hlaw in
/-- The count `S_n(α)` is uniform on `{0,…,n}`. -/
theorem reinf_linear_count_law (x0 : Bool) (n j : ℕ) :
    P.real {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = j} =
      if j ≤ n then 1 / ((n : ℝ) + 1) else 0 := by
  induction n generalizing j with
  | zero =>
    rcases j with _ | j
    · have : {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) 0 = 0} = univ := by
        ext ω; simp [reinfSα]
      rw [this]; simp
    · have : {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) 0 = j + 1} = ∅ := by
        ext ω; simp [reinfSα]
      rw [this]; simp
  | succ n ih =>
    set A := fun i => {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = i}
    set B := {ω | (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}
    have hB : MeasurableSet B :=
      measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
    have hA (i : ℕ) : MeasurableSet (A i) :=
      (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n).mono
        ((reinfFiltration U hU).le n) le_rfl (measurableSet_singleton i)
    have hstep := reinf_linear_step_prob P U hU hind hlaw x0 n
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    rcases j with _ | i
    · have : {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) (n + 1) = 0} = A 0 ∩ Bᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, A, B, reinf_linear_Sα_succ_nat]
        split_ifs with h <;> simp [h]
      rw [this, show A 0 ∩ Bᶜ = A 0 ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}
        from rfl, (hstep 0).2, ih 0]
      simp only [zero_le, ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    · have : {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) (n + 1) = i + 1} =
          (A i ∩ B) ∪ (A (i + 1) ∩ Bᶜ) := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_union, A, B, reinf_linear_Sα_succ_nat]
        split_ifs with h <;> simp [h]
      have hdisj : Disjoint (A i ∩ B) (A (i + 1) ∩ Bᶜ) :=
        Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
      rw [this, measureReal_union hdisj ((hA _).inter hB.compl), (hstep i).1,
        show A (i + 1) ∩ Bᶜ = A (i + 1) ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}
        from rfl, (hstep (i + 1)).2, ih i, ih (i + 1)]
      push_cast
      by_cases h1 : i + 1 ≤ n
      · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega)]
        field_simp; ring
      · by_cases h2 : i = n
        · subst h2
          rw [ite_eq_left le_rfl, ite_eq_right h1, ite_eq_left le_rfl]
          field_simp; ring
        · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right (by omega)]
          ring

include hU hind hlaw in
/-- Question 2(d), first half (lines 409–410), and solution lines 775–776
(induction): `M_n` is uniform on `{(1+k)/(n+2) : 0 ≤ k ≤ n}`. -/
theorem source_exam2425_reinforcement_linear_grid_law (x0 : Bool) (n : ℕ) :
    (∀ ω, ∃ k ≤ n, reinfLinM x0 (fun k => U k ω) n = (1 + k) / (n + 2)) ∧
    ∀ k ≤ n, P.real {ω | reinfLinM x0 (fun k => U k ω) n = (1 + k) / (n + 2)} = 1 / ((n : ℝ) + 1) := by
  refine ⟨fun ω => ⟨_, reinfSα_le _ n, rfl⟩, fun k hk => ?_⟩
  have : {ω | reinfLinM x0 (fun k => U k ω) n = (1 + k) / (n + 2)} =
      {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = k} := by
    ext ω
    simp only [mem_ofPred_eq, reinfLinM]
    rw [div_left_inj₀ (by positivity), add_right_inj, Nat.cast_inj]
  rw [this, reinf_linear_count_law P U hU hind hlaw x0 n k, ite_eq_left hk]

include hU hind hlaw in
theorem reinf_linear_count_lt (x0 : Bool) (n m : ℕ) (hm : m ≤ n + 1) :
    P.real {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n < m} = m / ((n : ℝ) + 1) := by
  have he : {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n < m} =
      ⋃ k ∈ Finset.range m, {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = k} := by
    ext ω; simp
  have hmeas (k : ℕ) : MeasurableSet {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = k} :=
    (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n).mono
      ((reinfFiltration U hU).le n) le_rfl (measurableSet_singleton k)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m))
      (fun k : ℕ => {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n = k}) :=
    fun i _ j _ hij => Set.disjoint_left.mpr fun ω (h1 : _ = i) (h2 : _ = j) =>
      hij (h1.symm.trans h2)
  rw [he, measureReal_biUnion_finset hdisj (fun k _ => hmeas k)]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [reinf_linear_count_law P U hU hind hlaw x0 n k,
      ite_eq_left (by have := Finset.mem_range.mp hk; omega)]]
  simp [div_eq_mul_inv]

include hU hind hlaw in
theorem reinf_linear_M_lt (x0 : Bool) (n : ℕ) (t : ℝ) (ht1 : t ≤ 1) :
    P.real {ω | reinfLinM x0 (fun k => U k ω) n < t} = (⌈t * (n + 2) - 1⌉₊ : ℝ) / ((n : ℝ) + 1) := by
  have he : {ω | reinfLinM x0 (fun k => U k ω) n < t} =
      {ω | reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n < ⌈t * (n + 2) - 1⌉₊} := by
    ext ω
    simp only [mem_ofPred_eq, reinfLinM, Nat.lt_ceil]
    rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [he, reinf_linear_count_lt P U hU hind hlaw x0 n _ ?_]
  rw [Nat.ceil_le]; push_cast; nlinarith

theorem reinf_ceil_tendsto (t : ℝ) (ht0 : 0 ≤ t) :
    Tendsto (fun n : ℕ => (⌈t * (n + 2) - 1⌉₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlow : Tendsto (fun n : ℕ => t + (t - 1) * (1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (h0.const_mul (t - 1))
  have hup : Tendsto (fun n : ℕ => t + t * (1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add (h0.const_mul t)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have := Nat.le_ceil (t * (n + 2) - 1)
    rw [le_div_iff₀ hn]
    have e : (t + (t - 1) * (1 / ((n : ℝ) + 1))) * (n + 1) = t * (n + 2) - 1 := by
      field_simp; ring
    rw [e]; exact this
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    have e : (t + t * (1 / ((n : ℝ) + 1))) * (n + 1) = t * (n + 2) := by
      field_simp; ring
    rw [e]
    by_cases ha : 0 ≤ t * (n + 2) - 1
    · have := Nat.ceil_lt_add_one ha; linarith
    · rw [Nat.ceil_eq_zero.mpr (by linarith)]; push_cast; positivity

omit [IsProbabilityMeasure P] in
theorem reinf_real_mono_ae [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

omit [IsProbabilityMeasure P] in
/-- Portmanteau-type bound: if `X_n → Y` almost surely and `O` is open, then
`ℙ(Y ∈ O) ≤ lim b_n` whenever `ℙ(X_n ∈ O) ≤ b_n`. -/
theorem reinf_open_limit_le [IsFiniteMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hX : ∀ n, Measurable (X n))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) (O : Set ℝ) (hO : IsOpen O)
    (b : ℕ → ℝ) (a : ℝ) (hb : Tendsto b atTop (𝓝 a)) (hle : ∀ n, P.real (X n ⁻¹' O) ≤ b n) :
    P.real (Y ⁻¹' O) ≤ a := by
  let C : ℕ → Set Ω := fun N => ⋂ n ∈ Ici N, X n ⁻¹' O
  have hCmono : Monotone C := fun N M hNM => biInter_subset_biInter_left fun n hn =>
    le_trans hNM hn
  have hC (N : ℕ) : P.real (C N) ≤ a := by
    refine ge_of_tendsto hb (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    exact (measureReal_mono (biInter_subset_of_mem (show n ∈ Ici N from hn))).trans (hle n)
  have hU := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ N, C N))).comp
    (tendsto_measure_iUnion_atTop (μ := P) hCmono)
  have hUle : P.real (⋃ N, C N) ≤ a := le_of_tendsto' hU fun N => hC N
  refine le_trans (reinf_real_mono_ae P ?_) hUle
  filter_upwards [hconv] with ω hω hYO
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω (hO.mem_nhds hYO))
  exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩

include hU hind hlaw in
/-- Question 2(d), second half (lines 409–410, « en déduire la loi de
`M_∞` »), solution lines 775–776 (convergence in law): the almost sure limit
`M_∞` of the martingale has the uniform law on `[0,1]`. -/
theorem source_exam2425_reinforcement_linear_limit_law (x0 : Bool) :
    HasLaw ((reinfFiltration U hU).limitProcess (fun n ω => reinfLinM x0 (fun k => U k ω) n) P)
      (volume.restrict (Icc (0 : ℝ) 1)) P := by
  obtain ⟨-, hMinf, hae, -⟩ := source_exam2425_reinforcement_linear_convergence P U hU hind hlaw x0
  set Minf := (reinfFiltration U hU).limitProcess (fun n ω => reinfLinM x0 (fun k => U k ω) n) P
  have hMm : Measurable Minf := hMinf.measurable
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => reinfLinM x0 (fun k => U k ω) n) atTop (𝓝 (Minf ω)) :=
    hae.mono fun ω h => h.1
  have hmem : ∀ᵐ ω ∂P, Minf ω ∈ Icc (0 : ℝ) 1 := hae.mono fun ω h => h.2
  have hXm (n : ℕ) : Measurable (fun ω => reinfLinM x0 (fun k => U k ω) n) :=
    reinfLinM_measurable U hU x0 n
  -- `ℙ(M_∞ < t) ≤ t` and `ℙ(M_∞ > t) ≤ 1 - t` for `0 ≤ t ≤ 1`.
  have hlt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P.real (Minf ⁻¹' Iio t) ≤ t :=
    reinf_open_limit_le P _ Minf hXm hconv _ isOpen_Iio _ t (reinf_ceil_tendsto t ht0)
      fun n => le_of_eq (reinf_linear_M_lt P U hU hind hlaw x0 n t ht1)
  have hgt (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : P.real (Minf ⁻¹' Ioi t) ≤ 1 - t := by
    refine reinf_open_limit_le P _ Minf hXm hconv _ isOpen_Ioi _ (1 - t)
      (tendsto_const_nhds.sub (reinf_ceil_tendsto t ht0)) fun n => ?_
    rw [← reinf_linear_M_lt P U hU hind hlaw x0 n t ht1]
    have hc : (fun ω => reinfLinM x0 (fun k => U k ω) n) ⁻¹' Ioi t ⊆
        {ω | reinfLinM x0 (fun k => U k ω) n < t}ᶜ := fun ω h => by
      simp only [mem_preimage, mem_Ioi] at h; simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
      exact h.le
    refine (measureReal_mono hc).trans (le_of_eq ?_)
    rw [measureReal_compl (measurableSet_lt (hXm n) measurable_const), probReal_univ]
  -- the distribution function
  have hcdf (t : ℝ) : P.real (Minf ⁻¹' Iic t) = max 0 (min t 1) := by
    rcases lt_or_ge t 0 with ht | ht
    · rw [max_eq_left (by simp [ht.le]), measureReal_congr (t := (∅ : Set Ω)) ?_]
      · simp
      · filter_upwards [hmem] with ω hω
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, eq_iff_iff, iff_false, not_le]
        exact lt_of_lt_of_le ht hω.1
    rcases lt_or_ge t 1 with ht1 | ht1
    · rw [min_eq_left ht1.le, max_eq_right ht]
      apply le_antisymm
      · -- approximate `t` from above inside `(t, 1]`
        have hseq : Tendsto (fun n : ℕ => t + (1 - t) * (1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
          simpa using tendsto_const_nhds.add
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 - t))
        refine ge_of_tendsto' hseq fun n => ?_
        have hpos : 0 < (1 - t) * (1 / ((n : ℝ) + 1)) := by
          have : 0 < 1 - t := by linarith
          positivity
        have hle1 : (1 - t) * (1 / ((n : ℝ) + 1)) ≤ 1 - t := by
          have : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          nlinarith
        refine le_trans (measureReal_mono fun ω h => ?_) (hlt _ (by linarith) (by linarith))
        simp only [mem_preimage, mem_Iic, mem_Iio] at h ⊢; linarith
      · rcases eq_or_lt_of_le ht with h0 | h0
        · rw [← h0]; exact measureReal_nonneg
        · have h := hgt t ht ht1.le
          have hc : Minf ⁻¹' Iic t = (Minf ⁻¹' Ioi t)ᶜ := by ext ω; simp
          rw [hc, measureReal_compl (hMm measurableSet_Ioi), probReal_univ]; linarith
    · rw [min_eq_right ht1, max_eq_right zero_le_one, measureReal_congr (t := (univ : Set Ω)) ?_,
        probReal_univ]
      filter_upwards [hmem] with ω hω
      simp only [mem_preimage, mem_Iic, mem_univ, eq_iff_iff, iff_true]
      exact le_trans hω.2 ht1
  refine ⟨hMm.aemeasurable, ?_⟩
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [isFiniteMeasure_restrict]; simp
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hMm measurableSet_Iic, ← ofReal_measureReal, hcdf,
    Measure.restrict_apply measurableSet_Iic]
  have hset : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [hset, Real.volume_Icc, sub_zero]
  rcases le_or_gt 0 (min t 1) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h.le, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h.le]

include hU hind hlaw in
/-- Solution display, lines 761–766, corrected (conditional) form:
`𝔼(1 + S_{n+1}(α) | ℱ_n) = 1 + S_n(α) + (1+S_n(α))/(n+2) = (2+(n+1))(1+S_n(α))/(2+n)`. -/
theorem source_exam2425_reinforcement_linear_solution_step_corrected (x0 : Bool) (n : ℕ) :
    P[fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) (n + 1) : ℝ) | reinfFiltration U hU n]
      =ᵐ[P] (fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ) +
        reinfLinM x0 (fun k => U k ω) n) ∧
    ∀ ω, 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ) + reinfLinM x0 (fun k => U k ω) n
      = (2 + ((n : ℝ) + 1)) * ((1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ)) / (2 + n)) := by
  set ℱ := reinfFiltration U hU
  set M := fun n ω => reinfLinM x0 (fun k => U k ω) n
  refine ⟨?_, fun ω => by simp only [reinfLinM]; field_simp; ring⟩
  let ind : Ω → ℝ := fun ω => if (U (n + 1) ω : ℝ) ≤ M n ω then 1 else 0
  have hind_int : Integrable ind P := by
    have hs : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ M n ω} :=
      measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
    have : ind = {ω | (U (n + 1) ω : ℝ) ≤ M n ω}.indicator (fun _ => 1) := by
      funext ω; simp [ind, Set.indicator_apply]
    rw [this]; exact (integrable_const 1).indicator hs
  have hSm : Measurable[ℱ n] (fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ)) :=
    measurable_const.add ((measurable_of_countable (fun m : ℕ => (m : ℝ))).comp
      (reinfSα_adapted reinfLin reinfLin_measurable x0 U hU n))
  have hSint : Integrable (fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ)) P :=
    (integrable_const ((n : ℝ) + 1)).mono' (hSm.mono (ℱ.le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have := reinfSα_le (reinfPath reinfLin x0 (fun k => U k ω)) n
        have h' : (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ) ≤ n := by exact_mod_cast this
        rw [Real.norm_of_nonneg (by positivity)]; linarith)
  have hsplit : (fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) (n + 1) : ℝ)) =
      (fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) n : ℝ)) + ind := by
    funext ω; simp only [Pi.add_apply, ind, M]; rw [reinf_linear_Sα_succ]; ring
  have hK := reinf_condExp_indicator_le P U hU hind hlaw n (M n) (reinfLinM_adapted U hU x0 n)
    (fun ω => reinfLinM_mem x0 _ n)
  rw [hsplit]
  refine (condExp_add hSint hind_int _).trans ?_
  rw [condExp_of_stronglyMeasurable (ℱ.le n) hSm.stronglyMeasurable hSint]
  filter_upwards [hK] with ω h
  rw [Pi.add_apply, h]

include hU hind hlaw in
/-- Solution display, lines 761–766, literal form (false): the middle line
replaces the conditional expectation by the unconditional
`𝔼(1_{U_{n+1} ≤ (1+S_n(α))/(n+2)})`, which equals `1/2` for every `n`; with
it the displayed equality fails at `n = 1`, on every model of the problem. -/
theorem source_exam2425_reinforcement_linear_solution_step_literal_counterexample (x0 : Bool) :
    (∀ n, ∫ ω, (if (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n then (1 : ℝ) else 0) ∂P = 1 / 2) ∧
    ¬ (P[fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) 2 : ℝ) | reinfFiltration U hU 1]
      =ᵐ[P] fun ω => 1 + (reinfSα (reinfPath reinfLin x0 (fun k => U k ω)) 1 : ℝ) +
        ∫ ω', (if (U 2 ω' : ℝ) ≤ reinfLinM x0 (fun k => U k ω') 1 then (1 : ℝ) else 0) ∂P) := by
  have hmart := source_exam2425_reinforcement_linear_martingale P U hU hind hlaw x0
  have hmean (n : ℕ) : ∫ ω, (if (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n then (1 : ℝ) else 0) ∂P
      = 1 / 2 := by
    have hs : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n} :=
      measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) (reinfLinM_measurable U hU x0 n)
    have e : (fun ω => if (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n then (1 : ℝ) else 0) =
        {ω | (U (n + 1) ω : ℝ) ≤ reinfLinM x0 (fun k => U k ω) n}.indicator (fun _ => 1) := by
      funext ω; simp [Set.indicator_apply]
    have hm := reinf_measure_inter_le P U hU hind hlaw n _ (reinfLinM_adapted U hU x0 n)
      (fun ω => reinfLinM_mem x0 _ n) univ MeasurableSet.univ
    rw [univ_inter, Measure.restrict_univ] at hm
    rw [e, integral_indicator_const _ hs, smul_eq_mul, mul_one, measureReal_def, hm,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (reinfLinM_mem x0 _ n).1)
        (reinfLinM_measurable U hU x0 n).aestronglyMeasurable]
    have h0 := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h0
    rw [← h0]
    simp [reinfLinM, reinfSα]
  refine ⟨hmean, fun hlit => ?_⟩
  have hcorr := (source_exam2425_reinforcement_linear_solution_step_corrected P U hU hind hlaw x0 1).1
  rw [hmean 1] at hlit
  have hae : ∀ᵐ ω ∂P, reinfLinM x0 (fun k => U k ω) 1 = 1 / 2 := by
    filter_upwards [hcorr.symm.trans hlit] with ω h
    linarith
  have hgrid := (source_exam2425_reinforcement_linear_grid_law P U hU hind hlaw x0 1).2 0 (by norm_num)
  have hnull : P.real {ω | reinfLinM x0 (fun k => U k ω) 1 = (1 + (0 : ℕ)) / ((1 : ℕ) + 2)} = 0 := by
    apply measureReal_mono_null (s₂ := {ω | ¬ reinfLinM x0 (fun k => U k ω) 1 = 1 / 2})
    · intro ω h; simp only [mem_ofPred_eq] at h ⊢; rw [h]; norm_num
    · rw [measureReal_eq_zero_iff]; exact ae_iff.mp hae
  rw [hnull] at hgrid
  norm_num at hgrid

end Law

end ProSto.Martingales
