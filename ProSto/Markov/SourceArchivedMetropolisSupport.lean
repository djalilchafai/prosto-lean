import ProSto.Markov.SourceMetropolisErgodicConsequences
import ProSto.Markov.SourceReversibleMeasureTheorem
import ProSto.Markov.SourcePositiveNullInvariantMeasures
import ProSto.Markov.FiniteSourceRootsSpectrum
import Mathlib.Algebra.BigOperators.Fin

/-! The archived Metropolis statement under its local and inherited support hypotheses. -/
open MeasureTheory Filter Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov

/-- A lazy directed cycle is irreducible, positive recurrent and aperiodic.
For a uniform target its Metropolis transition is the identity. -/
theorem archived_metropolis_one_way_proposal :
    ∃ R : Fin 3 → Fin 3 → ℝ, ∃ (hn : ∀ x y, 0 ≤ R x y) (hr : ∀ x, ∑' y, R x y = 1),
      let K := mhHastingsEntry (fun _ => (1/3 : ℝ)) R
      RealKernelIrreducible R ∧ (∀ x, sourceKernelPeriod R x = 1) ∧
      (∀ x, chapterPositiveRecurrent (realKernelENN R) (sourcePeriodENN_rows _ hn hr) x) ∧
      (∀ x y, K x y = if x=y then 1 else 0) ∧ ¬ RealKernelIrreducible K ∧
      ¬ Tendsto (fun n => realKernelPower K n 0 1) atTop (𝓝 (1/3 : ℝ)) := by
  let R := fun x y : Fin 3 => if y=x ∨ y=x+1 then (1/2 : ℝ) else 0
  let K := mhHastingsEntry (fun _ => (1/3 : ℝ)) R
  have nn x y : 0 ≤ R x y := by dsimp [R];split <;> norm_num
  have rows x : ∑' y, R x y = 1 := by fin_cases x <;> norm_num [R,tsum_fintype,Fin.sum_univ_three]
  have irr : RealKernelIrreducible R := by
    intro x y
    refine ⟨2,by omega,?_⟩
    fin_cases x <;> fin_cases y <;> norm_num [R,realKernelPower,realKernelComp,tsum_fintype,Fin.sum_univ_three]
  have identity x y : K x y = if x=y then 1 else 0 := by
    fin_cases x <;> fin_cases y <;>
      norm_num [K,R,mhHastingsEntry,mhOffDiagonalEntry,mhAcceptance,tsum_fintype,Fin.sum_univ_three]
  have powers (n : ℕ) (x y : Fin 3) : realKernelPower K n x y = if x=y then 1 else 0 := by
    induction n generalizing x y with
    | zero => rfl
    | succ n ih => simp [realKernelPower,realKernelComp,ih,identity]
  refine ⟨R,nn,rows,irr,sourceKernelPeriod_one_of_self_loop R nn rows irr (x:=0) (by norm_num [R]),
    (finite_and_infinite_positive_recurrence_examples.1 _ _ (finiteSource_real_irreducible_enn _ nn rows irr)
      inferInstance),identity,?_,?_⟩
  · intro h
    obtain ⟨n,_,pos⟩ := h 0 1
    change 0 < realKernelPower K n 0 1 at pos
    rw [powers] at pos
    norm_num at pos
  · change ¬Tendsto (fun n => realKernelPower K n 0 1) atTop (𝓝 (1/3 : ℝ))
    simp only [powers,show (0:Fin 3) ≠ 1 by decide,ite_false]
    intro h
    have := tendsto_nhds_unique h (tendsto_const_nhds (x := (0:ℝ)))
    norm_num at this

variable {E : Type*} [Countable E] [DecidableEq E] [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]

/-- Directed edges without a reverse edge are always rejected, so the
finite target and its normalization remain reversible without symmetric support. -/
theorem archived_metropolis_balance_arbitrary_support (μ : Measure E) [IsFiniteMeasure μ]
    (pos : ∀ x, 0 < μ.real {x}) (R : E → E → ℝ) (nr : ∀ x y, 0 ≤ R x y)
    (rows : ∀ x, ∑' y, R x y = 1) :
    let K := realKernelENN (mhHastingsEntry (fun x => μ.real {x}) R)
    let π := (μ univ)⁻¹ • μ
    SourceReversibleMeasure K μ ∧ chapterInvariantMeasure K μ ∧ IsProbabilityMeasure π ∧
      SourceReversibleMeasure K π ∧ chapterInvariantMeasure K π := by
  intro K π
  let m := fun x : E => μ.real {x}
  have flow (x y : E) : m x * mhHastingsEntry m R x y = m y * mhHastingsEntry m R y x := by
    by_cases e : x=y
    · subst y;rfl
    simp only [mhHastingsEntry,ite_eq_right e,ite_eq_right (Ne.symm e),mhAcceptance]
    by_cases px : 0 < R x y <;> by_cases py : 0 < R y x
    · simp only [ite_eq_left px,ite_eq_left py]
      rw [metropolis_off_diagonal_flow _ _ _ _ (pos x) (pos y) px py,
        metropolis_off_diagonal_flow _ _ _ _ (pos y) (pos x) py px,min_comm]
    · simp [px,py,le_antisymm (not_lt.mp py) (nr y x)]
    · simp [px,py,le_antisymm (not_lt.mp px) (nr x y)]
    · simp [px,py]
  have bal : SourceDetailedBalance (fun x => μ {x}) K := by
    intro x y
    simpa only [m,K,Measure.real,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _),realKernelENN] using congrArg ENNReal.ofReal (flow x y)
  have rev : SourceReversibleMeasure K μ := ⟨fun _ => measure_ne_top _ _,fun e => by
    have := pos (Classical.choice ‹Nonempty E›);simp [e] at this,bal⟩
  have hr := sourcePeriodENN_rows _ (fun i => (mhHastingsEntry_stochastic_row m R pos nr rows i).1)
    (fun i => (mhHastingsEntry_stochastic_row m R pos nr rows i).2.2)
  have normalized := finite_reversible_measure_normalization K μ rev (measure_ne_top _ _)
  exact ⟨rev,(reversible_incoming_balance _ hr μ rev).1,normalized.1,normalized.2,
    (reversible_incoming_balance _ hr π normalized.2).1⟩

/-- For any finite, everywhere-positive target measure, bilateral support gives
the normalized invariant law and the actual Metropolis marginal convergence. -/
theorem archived_metropolis_finite_target (μ : Measure E) [IsFiniteMeasure μ]
    (pos : ∀ x, 0 < μ.real {x}) (R : E → E → ℝ) (nr : ∀ x y, 0 ≤ R x y)
    (rows : ∀ x, ∑' y, R x y = 1) (symm : ∀ x y, R x y = 0 ↔ R y x = 0)
    (irr : RealKernelIrreducible R) (aper : ∀ x, sourceKernelPeriod R x = 1) :
    let K := mhHastingsEntry (fun x => μ.real {x}) R
    let π := (μ univ)⁻¹ • μ
    ∃ (kn : ∀ x y, 0 ≤ K x y) (kr : ∀ x, ∑' y, K x y = 1),
      SourceReversibleMeasure (realKernelENN K) μ ∧ chapterInvariantMeasure (realKernelENN K) μ ∧
      IsProbabilityMeasure π ∧ SourceReversibleMeasure (realKernelENN K) π ∧
      chapterInvariantMeasure (realKernelENN K) π ∧ RealKernelIrreducible K ∧
      (∀ x, sourceKernelPeriod K x = 1) ∧
      (∀ x, chapterPositiveRecurrent (realKernelENN K) (sourcePeriodENN_rows K kn kr) x) ∧
      ∀ ν : ProbabilityMeasure E, Tendsto (fun n => sourceTotalVariation
        (sourceKernelLawMeasure (realKernelENN K) ν n) π) atTop (𝓝 0) := by
  intro K π
  let z := Classical.choice ‹Nonempty E›
  have rr x := mhHastingsEntry_stochastic_row _ R pos nr rows x
  have kn x y := (rr x).1 y
  have kr x := (rr x).2.2
  have rn := sourcePeriodENN_rows K kn kr
  obtain ⟨rev,originalInv,pm,rπ,inv⟩ := archived_metropolis_balance_arbitrary_support μ pos R nr rows
  let : IsProbabilityMeasure π := pm
  have transfer := metropolis_reverse_support_and_period _ R pos nr rows symm
  have ki := transfer.2.2.1 irr
  have ka := transfer.2.2.2 aper
  have leads (x y : E) : sourceKernelLeads (realKernelENN K) x y := by
    obtain ⟨n,hn,p⟩ := ki x y
    exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K kn
      (realKernelPower_bounds_and_convolution_summable K kn kr).2 _ _ _).mp p⟩
  have pr := irreducible_invariantProbability_positiveRecurrent _ rn _ inv.2.2 (probabilityMeasure_atom_sum π pm) leads
  exact ⟨kn,kr,rev,originalInv,pm,rπ,inv,ki,ka,
    fun x => ⟨(sourceStateRecurrent_iff_actual_return _ _ x).mpr (pr.1 x),(pr.2 x).1⟩,
    fun ν => (doblin_two_law_stationary_substitution K kn kr ki z (ka z) π inv.2.2).2.2 ν inferInstance⟩
/-- The marginal of any original realization converges to the normalized
finite target under the support condition used in the main chapter. -/
theorem archived_metropolis_last_observation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure E) [IsFiniteMeasure μ] (pos : ∀ x, 0 < μ.real {x}) (R : E → E → ℝ)
    (nr : ∀ x y, 0 ≤ R x y) (rows : ∀ x, ∑' y, R x y = 1)
    (symm : ∀ x y, R x y = 0 ↔ R y x = 0) (irr : RealKernelIrreducible R)
    (aper : ∀ x, sourceKernelPeriod R x = 1) (S : SourceMarkovProcess Ω E)
    (original : S.transition = realKernelENN (mhHastingsEntry (fun x => μ.real {x}) R)) :
    Tendsto (fun n => sourceTotalVariation (S.measure.map fun ω => S.trajectory ω n) ((μ univ)⁻¹ • μ))
      atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lim⟩ := archived_metropolis_finite_target μ pos R nr rows symm irr aper
  let := S.probability
  let ν := S.measure.map fun ω => S.trajectory ω 0
  have p : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (sourceMarkovProcess_coordinate_measurable S 0).aemeasurable).mpr inferInstance
  have eq n : (S.measure.map fun ω => S.trajectory ω n) = sourceKernelLawMeasure
      (realKernelENN (mhHastingsEntry (fun x => μ.real {x}) R)) ν n :=
    (sourceMarkov_timeLaw_eq_initialAction S n).trans (by rw [original])
  exact (lim ⟨ν,p⟩).congr (fun n => congrArg (fun m => sourceTotalVariation m ((μ univ)⁻¹ • μ)) (eq n).symm)

end ProSto.Markov
