import ProSto.Poisson.InsurancePoissonRuinLadderIteration
import ProSto.Poisson.InsurancePoissonRuinLadderPositiveDivergence
import Mathlib.Data.EReal.Basic

/-! The printed iteration forces an actual unbounded ascending ladder, also
at capital zero: positive overshoots have the same marginal law. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinLadder_heights_atTop {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hc : 0 ≤ c)
    (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun j => insuranceRuinLadderHeight Z c j ω) atTop atTop := by
  apply insuranceRuinLadder_positive_gains_diverge P
    (insuranceRuinLadderGain Z c) (insuranceRuinLadderHeight Z c)
    (insuranceRuinLadderGain_measurable Z hZ c)
    (insuranceRuinLadderGain_identDistrib P Z hZ hi heq c hcross)
  filter_upwards [insuranceRuinLadder_iteration_ae P Z hZ hi heq c hcross] with ω hω
  intro j
  exact ⟨hc.trans_lt (hω j).2.1,(hω j).2.2⟩

theorem insuranceRuinLadder_limsup_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (c : ℝ) (hc : 0 ≤ c)
    (hcross : ∀ᵐ ω ∂P, insuranceRuinLadderFirstCrossing Z c ω ≠ ⊤) :
    ∀ᵐ ω ∂P, limsup (fun n => (insuranceRuinLadderSum Z n ω : EReal)) atTop = ⊤ := by
  have ht : ∀ᵐ ω ∂P, ∀ j, insuranceRuinLadderTimes Z c j ω ≠ ⊤ :=
    ae_all_iff.mpr (insuranceRuinLadderTimes_finite P Z hZ hi heq c hcross)
  filter_upwards [insuranceRuinLadder_heights_atTop P Z hZ hi heq c hc hcross,ht] with ω hH htω
  have hAbove (N : ℕ) (M : ℝ) : ∃ n, N ≤ n ∧ M < insuranceRuinLadderSum Z n ω := by
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hH.eventually (eventually_gt_atTop M))
    let j := max N J
    obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp (htω j)
    have hjn : j ≤ n := by
      have hh := insuranceRuinLadderTimes_lower_bound Z c j ω
      rw [← hn] at hh
      have hcoe (j n : ℕ) : ((j : WithTop ℕ) ≤ (n : WithTop ℕ)) ↔ j ≤ n := WithTop.coe_le_coe
      exact (hcoe j n).mp hh
    refine ⟨n,(le_max_left N J).trans hjn,?_⟩
    have hh := hJ j (le_max_right N J)
    unfold insuranceRuinLadderHeight at hh
    rw [← hn] at hh
    exact hh
  rw [Filter.limsup_eq,sInf_eq_top]
  intro a ha
  by_contra hne
  obtain ⟨M,hMa,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hne)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  obtain ⟨n,hNn,hMn⟩ := hAbove N M
  exact (not_lt_of_ge (hN n hNn)) (hMa.trans (EReal.coe_lt_coe_iff.mpr hMn))

end ProSto.Poisson
