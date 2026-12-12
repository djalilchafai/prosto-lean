import ProSto.Martingales.ContinuousLocalAttainedStoppingInfimum
import ProSto.Martingales.ContinuousLocalStoppingEventGate

/-! A raw minimum-attainment lemma for a convergent sequence gated strictly
before its limit, with one fallback candidate. This deterministic statement
will discharge, rather than assume, attainment in stopping-time selections. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_safeStoppingFamily (s : ℕ → WithTop ℝ≥0) (τ r : WithTop ℝ≥0) : ℕ → WithTop ℝ≥0
  | 0 => r
  | k+1 => if s k < τ then s k else ⊤

 theorem continuousLocal_safeStoppingFamily_attains (s : ℕ → WithTop ℝ≥0) (τ r : WithTop ℝ≥0)
    (hs : Tendsto s atTop (𝓝 τ)) :
    ∃ k, continuousLocal_safeStoppingFamily s τ r k=⨅ j, continuousLocal_safeStoppingFamily s τ r j := by
  classical
  let f := continuousLocal_safeStoppingFamily s τ r
  by_cases ha : ∃ j, s j < τ
  · obtain ⟨j,hj⟩ := ha
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (Ioi_mem_nhds hj))
    let M := max N (j+1)+1
    have hM : 0<M := by dsimp [M]; omega
    let V : Finset (WithTop ℝ≥0) := (Finset.range M).image f
    have hV : V.Nonempty := ⟨f 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hM,rfl⟩⟩
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem V hV)
    have hLeast (k : ℕ) (hk : k<M) : f i ≤ f k := by
      rw [he]
      exact Finset.min'_le V _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩)
    have hiBound : f i ≤ s j := by
      have hh := hLeast (j+1) (by dsimp [M]; omega)
      simpa only [f,continuousLocal_safeStoppingFamily,ite_eq_left hj] using hh
    have hAll (k : ℕ) : f i ≤ f k := by
      by_cases hk : k<M
      · exact hLeast k hk
      · have hkpos : 0<k := by omega
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hlN : N ≤ l := by dsimp [M] at hk; omega
        have hvl : s j < s l := hN l hlN
        change f i ≤ if s l < τ then s l else ⊤
        split_ifs
        · exact hiBound.trans hvl.le
        · exact le_top
    exact ⟨i,le_antisymm (le_iInf hAll) (iInf_le f i)⟩
  · push Not at ha
    refine ⟨0,?_⟩
    apply le_antisymm
    · apply le_iInf
      intro k
      cases k with
      | zero => exact le_rfl
      | succ k => change r ≤ if s k < τ then s k else ⊤; rw [ite_eq_right (not_lt.mpr (ha k))]; exact le_top
    · exact iInf_le _ 0

 theorem continuousLocal_safeStoppingFamily_lt (s : ℕ → WithTop ℝ≥0) (τ r : WithTop ℝ≥0)
    (ha : ∃ j, s j < τ) : (⨅ k, continuousLocal_safeStoppingFamily s τ r k)<τ := by
  obtain ⟨j,hj⟩ := ha
  exact lt_of_le_of_lt (iInf_le_of_le (j+1) (by rw [continuousLocal_safeStoppingFamily,ite_eq_left hj])) hj

end
end ProSto.Martingales
