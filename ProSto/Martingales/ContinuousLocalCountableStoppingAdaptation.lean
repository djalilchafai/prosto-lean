import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Countably-valued actual stopping times preserve raw adaptation of any
strongly adapted real process. No raw/AE path continuity, completeness or
right-continuity of the filtration is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_countable_stopped_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (hX : StronglyAdapted F X)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hRange : (range τ).Countable) :
    StronglyAdapted F (stoppedProcess X τ) := by
  classical
  let S : Set ℝ≥0 := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) ⁻¹' range τ
  have hS : S.Countable := hRange.preimage WithTop.coe_injective
  let : Countable S := hS.to_subtype
  intro t
  have hm : Measurable[F t] (stoppedProcess X τ t) := by
    let : MeasurableSpace Ω := F t
    apply measurable_of_isOpen
    intro U hU
    have he : (stoppedProcess X τ t) ⁻¹' U =
        ({ω | (t : WithTop ℝ≥0) ≤ τ ω} ∩ (X t ⁻¹' U)) ∪
        ⋃ q : S, if (q.val < t) then {ω | τ ω=(q.val : WithTop ℝ≥0)} ∩ (X q.val ⁻¹' U) else ∅ := by
      ext ω
      simp only [mem_preimage,mem_union,mem_inter_iff,mem_ofPred_eq,mem_iUnion]
      by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
      · have hv := stoppedProcess_eq_of_le (u := X) ht
        constructor
        · intro h
          exact Or.inl ⟨ht,hv ▸ h⟩
        · intro h
          rcases h with ⟨_,h⟩ | ⟨q,hq⟩
          · exact hv.symm ▸ h
          · split_ifs at hq with hqt
            · have hstop : (t : WithTop ℝ≥0) ≤ (q.val : WithTop ℝ≥0) := hq.1 ▸ ht
              exact False.elim ((not_le_of_gt hqt) (by exact_mod_cast hstop))
            · exact False.elim hq
      · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge ht
        cases hω : τ ω with
        | top => simp only [hω,not_top_lt] at hlt
        | coe s =>
          have hst : s < t := by exact_mod_cast (show (s : WithTop ℝ≥0) < t by simpa only [hω] using hlt)
          have hs : s ∈ S := ⟨ω,hω⟩
          have hv : stoppedProcess X τ t ω=X s ω := by
            rw [stoppedProcess_eq_of_ge hlt.le,hω,WithTop.untopA_eq_untop WithTop.coe_ne_top]
            rfl
          constructor
          · intro h
            right
            refine ⟨⟨s,hs⟩,?_⟩
            simp only [ite_eq_left hst,mem_inter_iff,mem_ofPred_eq,mem_preimage]
            exact ⟨hω,hv ▸ h⟩
          · intro h
            rcases h with ⟨hbad,_⟩ | ⟨q,hq⟩
            · exact False.elim (ht (hω.symm ▸ hbad))
            · split_ifs at hq with hqt
              · have hsq : s=q.val := WithTop.coe_injective (hω.symm.trans hq.1)
                exact hv.symm ▸ (hsq ▸ hq.2)
              · exact False.elim hq
    rw [he]
    apply MeasurableSet.union
    · exact (hτ.measurableSet_ge t).inter ((hX t).measurable hU.measurableSet)
    · apply MeasurableSet.iUnion
      intro q
      split_ifs with hqt
      · exact (F.mono hqt.le _ ((hτ.measurableSet_eq q.val).inter
          ((hX q.val).measurable hU.measurableSet)))
      · exact MeasurableSet.empty
  exact hm.stronglyMeasurable

end
end ProSto.Martingales
