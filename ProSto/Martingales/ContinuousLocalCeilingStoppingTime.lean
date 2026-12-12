import ProSto.Martingales.ContinuousLocalCeilingTimeGrid

/-! Upward grid rounding of an actual stopping time is an actual stopping
time on the same arbitrary filtration. Infinity is preserved explicitly. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_ceilingTime_le_iff {Ω : Type*} (δ : ℝ≥0) (hδ : 0<δ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    continuousLocal_ceilingTime δ τ ω ≤ t ↔
      ∃ n : ℕ, (n : ℝ≥0)*δ ≤ t ∧ τ ω ≤ ((n : ℝ≥0)*δ : ℝ≥0) := by
  cases hω : τ ω with
  | top =>
    simp only [continuousLocal_ceilingTime,hω,WithTop.map_top]
    constructor
    · intro h
      exact False.elim ((not_le.mpr (WithTop.coe_lt_top t)) h)
    · rintro ⟨n,_,h⟩
      exact False.elim ((not_le.mpr (WithTop.coe_lt_top ((n : ℝ≥0)*δ))) h)
  | coe x =>
    simp only [continuousLocal_ceilingTime,hω,WithTop.map_coe,WithTop.coe_le_coe]
    constructor
    · intro h
      exact ⟨Nat.ceil (x/δ),h,continuousLocal_ceilingGrid_lower δ x hδ⟩
    · rintro ⟨n,hnt,hxn⟩
      exact (continuousLocal_ceilingGrid_le_grid δ x hδ n hxn).trans hnt

 theorem continuousLocal_ceilingTime_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (δ : ℝ≥0) (hδ : 0<δ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    IsStoppingTime F (continuousLocal_ceilingTime δ τ) := by
  classical
  intro t
  have he : {ω | continuousLocal_ceilingTime δ τ ω ≤ (t : WithTop ℝ≥0)}=
      ⋃ n : ℕ, if (n : ℝ≥0)*δ ≤ t then {ω | τ ω ≤ ((n : ℝ≥0)*δ : ℝ≥0)} else ∅ := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion]
    rw [continuousLocal_ceilingTime_le_iff δ hδ τ ω t]
    constructor
    · rintro ⟨n,hn,hτn⟩
      exact ⟨n,by simpa only [ite_eq_left hn,mem_ofPred_eq] using hτn⟩
    · rintro ⟨n,hn⟩
      split_ifs at hn with hnt
      · exact ⟨n,hnt,hn⟩
      · exact False.elim hn
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  split_ifs with hn
  · exact F.mono hn _ (hτ ((n : ℝ≥0)*δ))
  · exact @MeasurableSet.empty Ω (F t)

end
end ProSto.Martingales
