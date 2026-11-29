import ProSto.Poisson.InsurancePoissonRuinLadderFirstCrossing
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-! A stationary-in-law strictly positive sequence cannot tend to zero on
an event of positive probability. No joint independence is required. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinLadder_identical_positive_zero_event
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n))
    (heq : ∀ n, IdentDistrib (U n) (U 0) P P)
    (hpos : ∀ᵐ ω ∂P, 0 < U 0 ω)
    (A : Set Ω) (hA : ∀ ω ∈ A, Tendsto (fun n => U n ω) atTop (𝓝 0)) : P A = 0 := by
  have hbound (ε : ℝ) (hε : 0 < ε) : P A ≤ P {ω | U 0 ω ≤ ε} := by
    let B (N : ℕ) : Set Ω := ⋂ n ≥ N, {ω | U n ω ≤ ε}
    have hm : Monotone B := by
      intro N M hNM ω hω
      simp only [B,mem_iInter,mem_ofPred_eq] at hω ⊢
      exact fun n hn => hω n (hNM.trans hn)
    have hsub : A ⊆ ⋃ N, B N := by
      intro ω hω
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((hA ω hω).eventually (gt_mem_nhds hε))
      exact mem_iUnion.mpr ⟨N,mem_iInter.mpr (fun n => mem_iInter.mpr (fun hn => (hN n hn).le))⟩
    calc
      P A ≤ P (⋃ N, B N) := measure_mono hsub
      _ = ⨆ N, P (B N) := hm.measure_iUnion
      _ ≤ P {ω | U 0 ω ≤ ε} := by
        apply iSup_le
        intro N
        calc
          P (B N) ≤ P {ω | U N ω ≤ ε} := measure_mono (fun ω hω =>
            (mem_iInter.mp (mem_iInter.mp hω N) le_rfl))
          _ = _ := (heq N).measure_mem_eq measurableSet_Iic
  let C (k : ℕ) : Set Ω := {ω | U 0 ω ≤ 1 / ((k:ℝ)+1)}
  have hanti : Antitone C := by
    intro i j hij ω hω
    change U 0 ω ≤ 1 / ((i:ℝ)+1)
    change U 0 ω ≤ 1 / ((j:ℝ)+1) at hω
    exact hω.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))
  have hnull : P (⋂ k, C k) = 0 := by
    apply measure_mono_null ?_ (show P {ω | ¬ 0 < U 0 ω} = 0 from ae_iff.mp hpos)
    intro ω hω
    simp only [mem_ofPred_eq,not_lt]
    by_contra hn
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (lt_of_not_ge hn)
    exact hk.not_ge (mem_iInter.mp hω k)
  apply le_antisymm ?_ bot_le
  calc
    P A ≤ ⨅ k, P (C k) := le_iInf fun k => hbound _ (by positivity)
    _ = P (⋂ k, C k) := (hanti.measure_iInter
      (fun k => (measurableSet_le (hU 0) measurable_const).nullMeasurableSet)
      ⟨0,measure_ne_top P _⟩).symm
    _ = 0 := hnull

end ProSto.Poisson
