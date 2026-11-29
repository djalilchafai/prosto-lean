import ProSto.Markov.SourceLatticeWalkTransition
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Markov.SourceSequenceConditionalChainRule

/-! On its original probability space the simple lattice walk is a
homogeneous Markov chain, `ch-markov.tex` lines 443–444. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
local notation "Lattice" => Fin d → ℤ

private theorem history_from_steps (X D a : ℕ → Lattice) (h : ∀ n, X (n+1) = X n + D n) (n : ℕ) :
    (∀ k ≤ n, X k = a k) ↔ X 0 = a 0 ∧ ∀ k < n, D k = a (k+1) - a k := by
  constructor
  · intro hh
    refine ⟨hh 0 (Nat.zero_le _), fun k hk => eq_sub_of_add_eq' ?_⟩
    rw [← hh k (by omega), ← h, hh (k+1) (by omega)]
  · rintro ⟨h0, hd⟩ k hk
    induction k with
    | zero => exact h0
    | succ k ih =>
      rw [h, ih (by omega), hd k (by omega)]
      abel

/-- The probability of every prescribed finite position history is a product
of the original initial mass and one-step masses, including null histories. -/
theorem latticeWalk_history_probability (P : Measure Ω) [IsProbabilityMeasure P] (hd : 0 < d)
    (X D : ℕ → Ω → Lattice) (hm : ∀ k, Measurable (D k))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) (a : ℕ → Lattice) (n : ℕ) :
    P (sequenceHistoryEvent X a n) = P {ω | X 0 ω = a 0} *
      ∏ j ∈ Finset.range n, latticeWalkStepKernel d hd (a j) {a (j+1)} := by
  let A (j : ℕ) : Set Lattice := {a (j+1) - a j}
  let C : Set (ℕ → Lattice) := ⋂ j ∈ Finset.range n, (fun w => w j) ⁻¹' A j
  have hC : MeasurableSet C := MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (measurableSet_singleton _).preimage (measurable_pi_apply j)
  have he : sequenceHistoryEvent X a n =ᵐ[P]
      (X 0 ⁻¹' {a 0}) ∩ ((fun ω k => D k ω) ⁻¹' C) := by
    filter_upwards [ae_all_iff.mpr step] with ω hω
    simpa only [sequenceHistoryEvent, A, C, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_iInter, Finset.mem_range, Set.mem_singleton_iff] using
        propext (history_from_steps (fun k => X k ω) (fun k => D k ω) a hω n)
  have heC : (fun ω k => D k ω) ⁻¹' C = ⋂ j ∈ Finset.range n, D j ⁻¹' A j := by
    ext ω
    simp [C]
  rw [measure_congr he, h0.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _) hC, heC,
    hi.measure_inter_preimage_eq_mul _ (fun j _ => measurableSet_singleton _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [← Measure.map_apply (hm j) (measurableSet_singleton _), (hU j).map_eq,
    latticeWalkStepKernel_displacement]

/-- Every realization under the chapter's independence assumptions yields
a primitive source Markov process on its original probability space, with
the specified initial law and the signed-neighbor transition matrix. -/
theorem latticeWalk_is_source_chain (P : Measure Ω) [IsProbabilityMeasure P] (hd : 0 < d)
    (X D : ℕ → Ω → Lattice) (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (D n))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) :
    ∃ S : SourceMarkovProcess Ω Lattice, S.measure = P ∧ S.trajectory = (fun ω n => X n ω) ∧
      S.initialLaw = (fun x => P.map (X 0) {x}) ∧
      S.transition = (fun x y => latticeWalkStepKernel d hd x {y}) := by
  let K := latticeWalkStepKernel d hd
  let ν := P.map (X 0)
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν, Measure.map_apply (hX 0)]
  let := latticeWalkStepKernel_markov d hd
  have hK (x : Lattice) : ∑' y, K x {y} = 1 := probabilityMeasure_atom_sum (K x) inferInstance
  have hinit (x : Lattice) : P {ω | X 0 ω = x} = ν {x} :=
    (Measure.map_apply (hX 0) (measurableSet_singleton x)).symm
  suffices hM : ∀ (n : ℕ) (a : Fin (n+1) → Lattice) (y : Lattice),
      P {ω | ∀ i : Fin (n+1), X i.val ω = a i} ≠ 0 →
      P {ω | (∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y} /
        P {ω | ∀ i : Fin (n+1), X i.val ω = a i} = K (a (Fin.last n)) {y} by
    exact ⟨sourceMarkovProcess_of_markov_condition X hX P inferInstance (fun x => ν {x})
      (probabilityMeasure_atom_sum ν hν) (fun x y => K x {y}) hK hinit hM, rfl, rfl, rfl, rfl⟩
  intro n a y hpos
  let b (j : ℕ) := if hj : j < n+1 then a ⟨j, hj⟩ else y
  have hhist (ω : Ω) : (∀ i : Fin (n+1), X i.val ω = a i) ↔ ω ∈ sequenceHistoryEvent X b n := by
    constructor
    · intro ha j hj
      simpa only [b, dite_eq_left (show j < n+1 by omega)] using ha ⟨j, by omega⟩
    · intro hb i
      simpa only [b, dite_eq_left i.isLt] using hb i.val (by omega)
  have hnext (ω : Ω) : ((∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y) ↔
      ω ∈ sequenceHistoryEvent X b (n+1) := by
    rw [hhist]
    constructor
    · rintro ⟨hb, hy⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · simpa [b] using hy
      · exact hb j (by omega)
    · intro hb
      exact ⟨fun j hj => hb j (by omega), by simpa [b] using hb (n+1) (le_refl _)⟩
  have hp := latticeWalk_history_probability P hd X D hm h0 hi hU step b
  have hstep : P (sequenceHistoryEvent X b (n+1)) = P (sequenceHistoryEvent X b n) * K (a (Fin.last n)) {y} := by
    rw [hp, hp n, Finset.prod_range_succ, mul_assoc]
    simp [K, b, Fin.last]
  have hn : {ω | ∀ i : Fin (n+1), X i.val ω = a i} = sequenceHistoryEvent X b n := Set.ext hhist
  have hn' : {ω | (∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y} = sequenceHistoryEvent X b (n+1) :=
    Set.ext hnext
  rw [hn] at hpos
  rw [hn', hn, hstep, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]

end ProSto.Markov
