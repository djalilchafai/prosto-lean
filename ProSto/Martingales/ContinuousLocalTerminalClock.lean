import ProSto.Martingales.ContinuousLocalSourceDefinitions
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-! Explicit terminal bracket notation for the French divergence event.
For an increasing clock, its extended terminal value is its actual limit;
being infinite is equivalent to real eventual growth at infinity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def sourceContinuousBracketTerminal {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω) : EReal :=
  ⨆ t : ℝ≥0, (A t ω : EReal)

 theorem continuousLocal_terminalClock_limit {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => A t ω)) :
    Tendsto (fun t : ℝ≥0 => (A t ω : EReal)) atTop (𝓝 (sourceContinuousBracketTerminal A ω)) := by
  apply tendsto_atTop_iSup
  intro s t hst
  change (A s ω : EReal) ≤ (A t ω : EReal)
  exact_mod_cast hm hst

 theorem continuousLocal_terminalClock_eq_nat_sup {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => A t ω)) :
    sourceContinuousBracketTerminal A ω=⨆ n : ℕ, (A (n : ℝ≥0) ω : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
    have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast hn
    exact le_trans (by exact_mod_cast hm htn)
      (le_iSup (fun k : ℕ => (A (k : ℝ≥0) ω : EReal)) n)
  · apply iSup_le
    intro n
    exact le_iSup (fun t : ℝ≥0 => (A t ω : EReal)) (n : ℝ≥0)

 theorem continuousLocal_terminalClock_eq_top_iff {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hm : Monotone (fun t => A t ω)) :
    sourceContinuousBracketTerminal A ω=⊤ ↔ sourceContinuousBracketDiverges A ω := by
  constructor
  · intro htop
    apply tendsto_atTop.mpr
    intro b
    have hb : (b : EReal)<⨆ t : ℝ≥0, (A t ω : EReal) := by
      rw [← sourceContinuousBracketTerminal,htop]
      exact EReal.coe_lt_top b
    obtain ⟨s,hs⟩ := lt_iSup_iff.mp hb
    have hsR : b<A s ω := by exact_mod_cast hs
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hsR.le.trans (hm ht)
  · intro hdiv
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro b
    obtain ⟨t,ht⟩ := (hdiv.eventually (eventually_ge_atTop (b+1))).exists
    have hlt : b<A t ω := by linarith
    exact lt_of_lt_of_le (by exact_mod_cast hlt)
      (le_iSup (fun s : ℝ≥0 => (A s ω : EReal)) t)

end
end ProSto.Martingales
