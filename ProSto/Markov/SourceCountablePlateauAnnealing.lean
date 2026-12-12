import ProSto.Markov.SourceGibbsLowTemperature
import ProSto.Markov.SourceMetropolisErgodicConsequences
import ProSto.Markov.SourceMeasureTotalVariationContraction
import Mathlib.Probability.Distributions.Uniform

/-! A precise sufficiently slow Metropolis schedule. The time spent at each
temperature may exceed any prescribed lower bound. -/
open Filter MeasureTheory ProSto.Appendices
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]

theorem countable_annealing_tv_triangle (η μ ν : Measure E) [IsProbabilityMeasure η]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation η ν ≤ sourceTotalVariation η μ + sourceTotalVariation μ ν := by
  simp only [sourceTotalVariation_halfL1]
  have d (p q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure q] :=
    ((sourceProbabilityMass_hasSum p).summable.sub (sourceProbabilityMass_hasSum q).summable).abs
  have h := (d η ν).tsum_le_tsum (fun x => abs_sub_le (sourceProbabilityMass η x)
    (sourceProbabilityMass μ x) (sourceProbabilityMass ν x)) ((d η μ).add (d μ ν))
  rw [Summable.tsum_add (d η μ) (d μ ν)] at h
  linarith

theorem countable_annealing_event_bound (η μ : Measure E) [IsProbabilityMeasure η] [IsProbabilityMeasure μ] (A : Set E) :
    |η.real A - μ.real A| ≤ sourceTotalVariation η μ := by
  change _ ≤ sSup (Set.range fun B : Set E => |η.real B - μ.real B|)
  refine le_csSup ?_ ⟨A,rfl⟩
  refine ⟨1,?_⟩
  rintro _ ⟨B,rfl⟩
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (measureReal_le_one.trans <| le_add_of_nonneg_right measureReal_nonneg),
    sub_le_iff_le_add.mpr (measureReal_le_one.trans <| le_add_of_nonneg_right measureReal_nonneg)⟩

set_option maxHeartbeats 1400000 in
/-- Hold inverse temperature k+1 to a chosen mixing accuracy, and then raise it.
Every within-plateau sampling offset converges to the global minimizer law. -/
theorem countable_metropolis_slow_plateau_annealing (V : E → ℝ) (base : ℝ) (hbase : 0 < base)
    (summableAt : Summable fun x => Real.exp (-(base*V x)))
    (β : ℕ → ℝ) (atBase : ∀ k, base ≤ β k) (grows : Tendsto β atTop atTop)
    (err : ℕ → ℝ) (epos : ∀ k, 0 < err k) (errLim : Tendsto err atTop (𝓝 0)) (R : E → E → ℝ)
    (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (support : ∀ x y, R x y = 0 ↔ R y x = 0) (irr : RealKernelIrreducible R)
    (aper : ∀ x, sourceKernelPeriod R x = 1) (initial : ProbabilityMeasure E) (lower : ℕ → ℕ) :
    let μ := fun k : ℕ => gibbsMeasure (fun x => β k * V x)
    let K := fun k => mhHastingsEntry (fun x => (μ k).real {x}) R
    let action := fun k => sourceKernelLawMeasure (realKernelENN (K k))
    ∃ (M : Finset E) (L : ℕ → ℕ) (ν : ℕ → ProbabilityMeasure E), M.Nonempty ∧
      (∀ x, x∈M ↔ ∀ y, V x ≤ V y) ∧ ν 0 = initial ∧ (∀ k, 0 < L k ∧ lower k ≤ L k) ∧
      (∀ k, (ν (k+1) : Measure E) = action k (ν k) (L k)) ∧
      (∀ k, sourceTotalVariation (ν (k+1)) (μ k) < err k) ∧
      (∀ k x y, x ≠ y → 0 < R x y → 0 < K k x y) ∧
      ∀ (j : ℕ → ℕ) (A : Set E), Tendsto (fun k => (action k (ν k) (j k)).real A)
        atTop (𝓝 (((A ∩ (M : Set E)).ncard : ℝ) / M.card)) := by
  classical
  intro μ K action
  obtain ⟨z,M,nz,mem,least,pmAt,conv,_⟩ := gibbs_low_temperature_uniform_limit V base hbase summableAt
  have summ (k : ℕ) : Summable (fun x => Real.exp (-(β k * V x))) := by
    let c := β k-base
    have dom x : Real.exp (-(β k * V x)) ≤ Real.exp (-(c*V z)) * Real.exp (-(base*V x)) := by
      rw [←Real.exp_add,Real.exp_le_exp]
      have h := mul_le_mul_of_nonneg_left (least x) (sub_nonneg.mpr (atBase k))
      dsimp [c];nlinarith
    exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) dom (summableAt.mul_left _)
  have stat k := gibbs_probability_and_atoms (fun x => β k*V x) (summ k)
  have pm (k : ℕ) : IsProbabilityMeasure (μ k) := (stat k).2.1
  have p (k : ℕ) (x : E) : 0 < (μ k).real {x} := ((stat k).2.2 x).2
  have rr k := mhHastingsEntry_stochastic_row _ R (p k) nr rows
  have kn k x y : 0 ≤ K k x y := (rr k x).1 y
  have kr k x : ∑' y, K k x y = 1 := (rr k x).2.2
  have kp k (η : ProbabilityMeasure E) n : IsProbabilityMeasure (action k η n) :=
    sourceKernelLawMeasure_probability _ (sourcePeriodENN_rows _ (kn k) (kr k)) η inferInstance n
  have inv k : InvariantENNWeight (realKernelENN (K k)) (fun x => μ k {x}) := by
    let := pm k
    apply source_reversible_implies_invariant _ _ (sourcePeriodENN_rows _ (kn k) (kr k))
    intro x y
    have h := metropolis_hastings_detailed_balance _ R (p k) nr rows support x y
    simpa only [K,Measure.real,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top (μ k) _),realKernelENN] using congrArg ENNReal.ofReal h
  have mixing (k : ℕ) (η : ProbabilityMeasure E) :
      Tendsto (fun n => sourceTotalVariation (action k η n) (μ k)) atTop (𝓝 0) := by
    let := pm k
    have transfer := metropolis_reverse_support_and_period _ R (p k) nr rows support
    let x : E := Classical.choice ‹Nonempty E›
    exact (doblin_two_law_stationary_substitution (K k) (kn k) (kr k) (transfer.2.2.1 irr) x
      (transfer.2.2.2 aper x) (μ k) (inv k)).2.2 η inferInstance
  have chooseTime (k : ℕ) (η : ProbabilityMeasure E) :
      ∃ n : ℕ, 0 < n ∧ lower k ≤ n ∧ sourceTotalVariation (action k η n) (μ k) < err k := by
    have e := epos k
    obtain ⟨s,hs⟩ := eventually_atTop.mp ((mixing k η).eventually_lt_const e)
    exact ⟨max (max s (lower k)) 1,by omega,by omega, hs _ (by omega)⟩
  choose length len using chooseTime
  let ν : ℕ → ProbabilityMeasure E := Nat.rec (motive := fun _ => ProbabilityMeasure E) initial
    (fun i (η : ProbabilityMeasure E) => ⟨action i η (length i η),kp i η (length i η)⟩)
  let L k := length k (ν k)
  have step (k : ℕ) : (ν (k+1) : Measure E) = action k (ν k) (L k) := rfl
  have close (k : ℕ) : sourceTotalVariation (ν (k+1)) (μ k) < err k := by
    rw [step];exact (len k (ν k)).2.2
  have muLim (A : Set E) : Tendsto (fun k : ℕ => (μ k).real A) atTop
      (𝓝 (((A ∩ (M : Set E)).ncard : ℝ) / M.card)) := (conv A).comp grows
  let π := Measure.uniformOfFinset M
  have : IsProbabilityMeasure π := by
    constructor
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true_of_mem (fun _ _ => trivial)]
    exact ENNReal.div_self (by simpa using nz.ne_empty) (by simp)
  have uni (A : Set E) : π.real A = ((A ∩ (M : Set E)).ncard : ℝ) / M.card := by
    have e : A ∩ (M : Set E) = ((M.filter (· ∈ A) : Finset E) : Set E) := by ext; simp [and_comm]
    rw [Measure.real,Measure.uniformOfFinset_apply,e,Set.ncard_coe_finset]
    simp
  have tv : Tendsto (fun k => sourceTotalVariation (μ k) π) atTop (𝓝 0) := by
    let : ∀ k, IsProbabilityMeasure (μ k) := pm
    exact (sourceTotalVariation_convergence_three π μ).2.mp (fun x => by simpa only [←uni,Measure.real] using muLim {x})
  have adjacent : Tendsto (fun k => sourceTotalVariation (μ k) (μ (k+1))) atTop (𝓝 0) := by
    let : ∀ k, IsProbabilityMeasure (μ k) := pm
    have sym k : sourceTotalVariation π (μ k) = sourceTotalVariation (μ k) π := by
      simp only [sourceTotalVariation_halfL1,abs_sub_comm (sourceProbabilityMass π _)]
    apply squeeze_zero (fun k => (sourceTotalVariation_mem_Icc _ _).1)
      (fun k => (countable_annealing_tv_triangle (μ k) π (μ (k+1))).trans_eq (by rw [sym]))
    simpa only [Function.comp_apply,zero_add] using tv.add (tv.comp (tendsto_add_atTop_nat 1))
  refine ⟨M,L,ν,nz,fun x => (mem x).trans ⟨fun e y => e ▸ least y,fun h => le_antisymm (h z) (least x)⟩,
    rfl,fun k => ⟨(len _ _).1,(len _ _).2.1⟩,step,close,?_,?_⟩
  · intro k x y ne h
    exact (metropolis_off_diagonal_support_iff _ _ (p k) nr support x y ne).mpr h
  · intro j A
    have start (k : ℕ) : sourceTotalVariation (ν (k+1)) (μ (k+1)) ≤
        err k + sourceTotalVariation (μ k) (μ (k+1)) := by
      let := pm k
      let := pm (k+1)
      exact (countable_annealing_tv_triangle _ (μ k) _).trans (add_le_add_left (close k).le _)
    have bound (k : ℕ) : |(action k (ν k) (j k)).real A - (μ k).real A| ≤ sourceTotalVariation (ν k) (μ k) := by
      let := pm k
      let := kp k (ν k) (j k)
      have invLaw : chapterInvariantMeasure (realKernelENN (K k)) (μ k) :=
        ⟨MeasureTheory.IsProbabilityMeasure.ne_zero (μ := μ k),fun _ => measure_ne_top _ _,inv k⟩
      have ct := (source_measure_tv_contraction_steps (K k) (kn k) (kr k) (μ k) (ν k)).2.1 invLaw
      have nn : Antitone (fun n => sourceTotalVariation (action k (ν k) n) (μ k)) := antitone_nat_of_succ_le ct
      have zero : action k (ν k) 0 = (ν k : Measure E) := by
        apply Measure.ext_of_singleton;intro y
        rw [show action k (ν k) 0 {y} = _ from sourceKernelLawMeasure_singleton _ _ _ _]
        simp [countableKernelPower]
      exact (countable_annealing_event_bound _ _ A).trans ((nn (Nat.zero_le _)).trans_eq (congrArg (fun m => sourceTotalVariation m (μ k)) zero))
    have diff := squeeze_zero (fun k : ℕ => abs_nonneg _) (fun k => (bound (k+1)).trans (start k))
      (show Tendsto (fun k => err k + sourceTotalVariation (μ k) (μ (k+1))) atTop (𝓝 0) by
        simpa only [add_zero] using errLim.add adjacent)
    have diff' := (tendsto_zero_iff_abs_tendsto_zero _).mpr diff
    have total := diff'.add ((muLim A).comp (tendsto_add_atTop_nat 1))
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using total
end ProSto.Markov
