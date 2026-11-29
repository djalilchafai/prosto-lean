import ProSto.Markov.SourceGeneralMarkovCoupling
import ProSto.Markov.SourceIndependentCouplingConstruction
import ProSto.Markov.SourcePositiveAndNullExamples
import ProSto.Markov.SourceKernelLawMeasures

/-! Product-chain diagonal entrance, its dependence on both initial laws,
and its probability under the aperiodic positive-recurrent hypotheses. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem meeting_survival_product_path_law (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hk : R.transition = S.transition) (z : E) (n : ℕ) :
    let J := independentProductSourceProcess S R hk
    let H := {η : ℕ → E × E | (n : WithTop ℕ) < sourcePathFirstHit couplingDiagonal η}
    (∀ ω, independentMeetingTime S R ω =
      sInf ((fun j : ℕ => (j : WithTop ℕ)) '' {j | J.trajectory ω j ∈ couplingDiagonal})) ∧
    (S.measure.prod R.measure) {ω | (n : WithTop ℕ) < independentMeetingTime S R ω} =
      (ProSto.Poisson.nonExplosionConstructCmPathLaw (independentProductWeight S.initialLaw R.initialLaw)
        J.initialLaw_sum (independentProductKernel S.transition) J.transition_row_sum (z,z)) H := by
  intro J H
  have hz : IsSourceKernelCoupling J.measure S.transition J.trajectory :=
    (source_independent_coupling_exists S R hk).1
  refine ⟨fun ω => ((source_coupling_meeting_time hz).2 ω).1,?_⟩
  have hH : MeasurableSet H := by
    have eq : H = (⋃ j : Fin (n+1), {η : ℕ → E × E | η j.val ∈ couplingDiagonal})ᶜ := by
      ext η
      change (n : WithTop ℕ) < sourcePathFirstHit couplingDiagonal η ↔ _
      rw [sourcePathFirstHit_survival]
      simp only [mem_compl_iff,mem_iUnion,mem_ofPred_eq,not_iff_not]
      exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,by omega⟩,h⟩,fun ⟨j,h⟩ => ⟨j,j.isLt |> Nat.le_of_lt_succ,h⟩⟩
    rw [eq]
    exact (MeasurableSet.iUnion fun j => (Set.to_countable couplingDiagonal).measurableSet.preimage
      (measurable_pi_apply j.val)).compl
  change J.measure (J.trajectory ⁻¹' H) = _
  rw [← Measure.map_apply J.measurable_trajectory hH,sourceMarkovProcess_map_eq_canonical J (z,z)]
  rfl

theorem doblin_product_recurrence_steps (K : E → E → ℝ) (hn : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1) (hi : RealKernelIrreducible K) (z : E)
    (aper : sourceKernelPeriod K z = 1) (μ : Measure E) [IsProbabilityMeasure μ]
    (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let Q := realKernelENN K
    let D := independentProductKernel Q
    let rd := independentProductKernel_row_sum Q (sourcePeriodENN_rows K hn hr)
    (∀ a b : E × E, ∃ r₁ r₂ : ℕ, (∀ n ≥ r₁, 0 < countableKernelPower Q n a.1 b.1) ∧
      (∀ n ≥ r₂, 0 < countableKernelPower Q n a.2 b.2) ∧
      ∀ n ≥ max r₁ r₂, 0 < countableKernelPower D n a b) ∧
    (∀ a b, sourceKernelLeads D a b) ∧ InvariantENNWeight D (fun a => (μ.prod μ) {a}) ∧
    ∀ a, chapterPositiveRecurrent D rd a := by
  intro Q D rd
  have ev := coupling_period_one_eventual_positive K hn hr hi z aper
  have recp := independentProductKernel_positiveRecurrent_of_eventualPositive Q
    (sourcePeriodENN_rows K hn hr) ev _ inv (probabilityMeasure_atom_sum μ inferInstance)
  refine ⟨?_,independentProductKernel_irreducible_of_eventualPositive Q ev,?_,
    fun a => ⟨(sourceStateRecurrent_iff_actual_return D rd a).2 (recp.1 a),recp.2 a⟩⟩
  · intro a b
    obtain ⟨r₁,h₁⟩ := ev a.1 b.1
    obtain ⟨r₂,h₂⟩ := ev a.2 b.2
    refine ⟨r₁,r₂,h₁,h₂,fun n h => ?_⟩
    rw [independentProductKernel_power]
    exact ENNReal.mul_pos (h₁ n (le_trans (le_max_left ..) h)).ne' (h₂ n (le_trans (le_max_right ..) h)).ne'
  · have e : (fun a : E × E => (μ.prod μ) {a}) = independentProductWeight (fun x => μ {x}) (fun x => μ {x}) := by
      funext a
      rw [show ({a} : Set (E×E)) = {a.1} ×ˢ {a.2} by ext p; simp [Prod.ext_iff],Measure.prod_prod]
      rfl
    rw [e]; exact independentProductWeight_invariant Q _ _ inv inv

theorem independent_meeting_probability_one_and_tail (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hk : R.transition = S.transition) (K : E → E → ℝ)
    (hs : S.transition = realKernelENN K) (hn : ∀ x y, 0 ≤ K x y) (hr : ∀ x, ∑' y, K x y = 1)
    (hi : RealKernelIrreducible K) (z : E) (aper : sourceKernelPeriod K z = 1)
    (μ : Measure E) [IsProbabilityMeasure μ] (inv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) :
    let P := S.measure.prod R.measure
    let T := independentMeetingTime S R
    P {ω | T ω < ⊤} = 1 ∧ P {ω | T ω = ⊤} = 0 ∧
    Tendsto (fun n : ℕ => P.real {ω | (n : WithTop ℕ) < T ω}) atTop (𝓝 (P.real {ω | T ω=⊤})) := by
  intro P T
  let := S.probability
  let := R.probability
  let : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have ht := independentMeetingTime_isStoppingTime S R hk
  have ev := coupling_period_one_eventual_positive K hn hr hi z aper
  have finite : ∀ᵐ ω ∂P, T ω < ⊤ := independentMeetingTime_finite_ae S R hk (hs ▸ ev) μ inferInstance (hs ▸ inv) z
  have nul : P {ω | T ω=⊤} = 0 := by
    have h : ∀ᵐ ω ∂P, T ω ≠ ⊤ := finite.mono fun _ h => h.ne
    simpa only [not_not] using ae_iff.mp h
  have hm := (source_coupling_meeting_time (source_independent_coupling_exists S R hk).1).1
  have one := (mem_ae_iff_prob_eq_one (measurableSet_lt hm measurable_const)).mp finite
  refine ⟨one,nul,?_⟩
  simpa only [Measure.real_def,nul,ENNReal.toReal_zero] using
    coupling_stoppingTime_survival_tendsto_zero P _ T ht finite

end ProSto.Markov
