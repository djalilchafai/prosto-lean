import ProSto.Poisson.InsurancePoissonRuinLadderIdenticalPositive

/-! Divergence of accumulated strictly positive gains with a fixed marginal
law, including the case where no fixed deterministic positive lower bound
on each gain is available. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinLadder_positive_gains_diverge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U H : ℕ → Ω → ℝ) (hU : ∀ n, Measurable (U n))
    (heq : ∀ n, IdentDistrib (U n) (U 0) P P)
    (hg : ∀ᵐ ω ∂P, ∀ j, 0 < U j ω ∧ H (j+1) ω = H j ω + U j ω) :
    ∀ᵐ ω ∂P, Tendsto (fun j => H j ω) atTop atTop := by
  let G : Set Ω := {ω | ∀ j, 0 < U j ω ∧ H (j+1) ω = H j ω + U j ω}
  let A : Set Ω := {ω | ω ∈ G ∧ BddAbove (range (fun j => H j ω))}
  have hmono (ω : Ω) (hω : ω ∈ G) : Monotone (fun j => H j ω) := by
    apply monotone_nat_of_le_succ
    intro j
    rw [(hω j).2]
    exact le_add_of_nonneg_right (hω j).1.le
  have hzero (ω : Ω) (hω : ω ∈ A) : Tendsto (fun n => U n ω) atTop (𝓝 0) := by
    have hh := tendsto_atTop_ciSup (hmono ω hω.1) hω.2
    have hd := (hh.comp (tendsto_add_atTop_nat 1)).sub hh
    have he (j : ℕ) : U j ω = H (j+1) ω-H j ω := by linarith [(hω.1 j).2]
    simpa only [he,Function.comp_def,sub_self] using hd
  have hnull : P A = 0 := insuranceRuinLadder_identical_positive_zero_event P U hU heq
    (hg.mono fun _ h => (h 0).1) A hzero
  have ha : ∀ᵐ ω ∂P, ω ∉ A := by
    apply ae_iff.mpr
    simpa only [not_not] using (show P {ω | ω ∈ A} = 0 from hnull)
  filter_upwards [hg,ha] with ω hω hnot
  have hb : ¬ BddAbove (range (fun j => H j ω)) := fun hb => hnot ⟨hω,hb⟩
  apply (hmono ω hω).tendsto_atTop_atTop_iff.mpr
  intro b
  obtain ⟨x,⟨j,rfl⟩,hj⟩ := not_bddAbove_iff.mp hb b
  exact ⟨j,hj.le⟩

end ProSto.Poisson
