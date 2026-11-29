import ProSto.Martingales.DoobStoppingSourceProcess

/-! Finite-time stopped-process partition, predictable indicator and path behavior. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω} (F : Filtration ℕ m)
  (X : ℕ → Ω → ℝ) (T : Ω → WithTop ℕ)

/-- The stopped path follows X until T, and retains its value at a finite T. -/
theorem source_stopped_process_path (n : ℕ) (ω : Ω) :
    ((n : WithTop ℕ) ≤ T ω → stoppedProcess X T n ω = X n ω) ∧
    (∀ k : ℕ, T ω = k → k ≤ n → stoppedProcess X T n ω = X k ω) := by
  refine ⟨stoppedProcess_eq_of_le, fun k hk hkn => ?_⟩
  rw [stoppedProcess_eq_of_ge (u := X) (i := n) (show T ω ≤ n from hk ▸ by exact_mod_cast hkn), hk]
  exact congrArg (fun j : ℕ => X j ω) (WithTop.untopD_coe (Classical.arbitrary ℕ) k)

theorem source_stopped_process_indicator (hT : IsStoppingTime F T) :
    IsStronglyPredictable F (sourceStoppingIntegrand T) ∧
    Adapted F (sourceStoppingIntegrand T) ∧
    (∀ k ω, sourceStoppingIntegrand T k ω =
      1 - (if T ω < (k : WithTop ℕ) then 1 else 0)) ∧
    (∀ j : ℕ, {ω | T ω < (j+1 : ℕ)} = {ω | T ω ≤ j} ∧
      MeasurableSet[F j] {ω | T ω < (j+1 : ℕ)} ∧ MeasurableSet[F (j+1)] {ω | T ω < (j+1 : ℕ)}) := by
  have hp := (sourceStoppingIntegrand_properties F T hT).1
  refine ⟨hp, fun k => (hp.stronglyAdapted k).measurable, ?_, ?_⟩
  · intro k ω
    by_cases h : T ω < (k : WithTop ℕ)
    · simp [sourceStoppingIntegrand, h, not_le.mpr h]
    · simp [sourceStoppingIntegrand, h, not_lt.mp h]
  · intro j
    have he : {ω | T ω < (j+1 : ℕ)} = {ω | T ω ≤ j} := by
      ext ω
      cases h : T ω with
      | top => simp [h]
      | coe k => simp only [mem_ofPred_eq, h, Nat.cast_withTop, WithTop.coe_lt_coe, WithTop.coe_le_coe, Nat.lt_succ_iff]
    exact ⟨he, he ▸ hT j, he ▸ F.mono (Nat.le_succ j) _ (hT j)⟩

/-- Both decompositions of the preimage, with infinity included in the first union. -/
theorem source_stopped_process_partition (hX : Adapted F X) (hT : IsStoppingTime F T)
    (C : Set ℝ) (hc : MeasurableSet C) (n : ℕ) :
    let A := (stoppedProcess X T n) ⁻¹' C
    A = ⋃ k : WithTop ℕ, A ∩ {ω | T ω = k} ∧
    A = (⋃ k ≤ n, (X k ⁻¹' C) ∩ {ω | T ω = (k : WithTop ℕ)}) ∪
      ((X n ⁻¹' C) ∩ {ω | T ω ≤ n}ᶜ) ∧ MeasurableSet[F n] A := by
  intro A
  have he : A = (⋃ k ≤ n, (X k ⁻¹' C) ∩ {ω | T ω = (k : WithTop ℕ)}) ∪
      ((X n ⁻¹' C) ∩ {ω | T ω ≤ n}ᶜ) := by
    ext ω
    change stoppedProcess X T n ω ∈ C ↔ _
    simp only [mem_union,mem_iUnion,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_compl_iff]
    have path := source_stopped_process_path X T n ω
    constructor
    · intro h
      by_cases ht : T ω ≤ n
      · obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top ht)
        have hkn : k ≤ n := by rw [← hk] at ht; exact WithTop.coe_le_coe.mp ht
        exact Or.inl ⟨k,hkn,path.2 k hk.symm hkn ▸ h,hk.symm⟩
      · exact Or.inr ⟨path.1 (le_of_not_ge ht) ▸ h,ht⟩
    · rintro (⟨k,hkn,hk,ht⟩ | ⟨hx,ht⟩)
      · rwa [path.2 k ht hkn]
      · rwa [path.1 (le_of_not_ge ht)]
  refine ⟨?_, he, ?_⟩
  · ext ω; simp
  · rw [he]
    refine (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk : k ≤ n =>
      F.mono hk _ (((hX k) hc).inter (hT.measurableSet_eq k))).union
      (((hX n) hc).inter (hT n).compl)

theorem source_stopped_process_adapted_transform (hX : Adapted F X) (hT : IsStoppingTime F T) :
    Adapted F (stoppedProcess X T) ∧
    ∀ n ω, stoppedProcess X T n ω = X 0 ω + discreteTransform (sourceStoppingIntegrand T) X n ω := by
  have hp := (source_stopped_process_indicator F T hT).2.1
  have ht := discreteTransform_adapted F (sourceStoppingIntegrand T) X hp hX
  refine ⟨fun n => ?_,source_stoppedProcess_eq_initial_transform X T⟩
  have he : stoppedProcess X T n = fun ω =>
    X 0 ω + discreteTransform (sourceStoppingIntegrand T) X n ω := by
    funext ω
    exact source_stoppedProcess_eq_initial_transform X T n ω
  rw [he]
  exact ((hX 0).mono (F.mono (Nat.zero_le n)) le_rfl).add (ht n)

end ProSto.Martingales
