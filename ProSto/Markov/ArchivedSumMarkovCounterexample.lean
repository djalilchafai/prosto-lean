import ProSto.Markov.SourceInhomogeneousMarkovHistory
import ProSto.Basics.UniformFairBitsModels
import Mathlib.Probability.Martingale.Basic

/-! French Markov lines 1564–1569, archived example on one fair bit. -/

open MeasureTheory ProbabilityTheory Set ProSto.Basics
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

theorem deterministic_update_markov_on_histories {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (f : ℕ → E → E)
    (hf : ∀ n ω, X (n+1) ω = f n (X n ω)) : IsMarkovOnHistories P X := by
  classical
  intro n x hpos y
  let H := sequenceHistoryEvent X x n
  let B := {ω | X n ω = x n}
  let A := {ω | X (n+1) ω = y}
  have hmB : MeasurableSet B := (hX _) (measurableSet_singleton _)
  have hsub : H ⊆ B := fun _ hh => hh _ le_rfl
  have hmH : MeasurableSet H :=
    MeasurableSet.iInter (fun j : ℕ => MeasurableSet.iInter (fun _ : j ≤ n =>
      (show MeasurableSet {ω | X j ω = x j} from (hX j) (measurableSet_singleton (x j))))) |> fun h => by
        simpa [H,sequenceHistoryEvent,ofPred_forall] using h
  have comp (D : Set Ω) (hd : MeasurableSet D) (hs : D ⊆ B) (hp : 0 < P D) :
      P[A | D] = if f n (x n) = y then 1 else 0 := by
    rw [cond_apply hd]
    split_ifs with hy
    · have hDA : D ∩ A = D := inter_eq_left.mpr fun ω hω =>
        (hf n ω).trans ((congrArg (f n) (hs hω)).trans hy)
      rw [hDA,ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]
    · have hDA : D ∩ A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω ⟨hD,hA⟩ =>
        hy (((congrArg (f n) (hs hD)).symm.trans (hf n ω).symm).trans hA)
      rw [hDA,measure_empty,mul_zero]
  exact (comp H hmH hsub hpos).trans (comp B hmB Subset.rfl (hpos.trans_le (measure_mono hsub))).symm

private def bitValue (b : Fin 2) : ℝ := if b=0 then -1 else 1
private def frozenBit (_n : ℕ) (b : Fin 2) : ℝ := bitValue b
private def alternatingBit (n : ℕ) (b : Fin 2) : ℝ := (-1:ℝ)^n * bitValue b

/-- The two homogeneous deterministic updates are the identity and negation.
Their sum equals twice U at even times and zero at odd times, and loses the
Markov property on its original two-point probability space. -/
theorem archived_sum_markov_counterexample :
    ∃ (U : Fin 2 → ℝ) (X Y : ℕ → Fin 2 → ℝ),
      (∀ n ω, X n ω = U ω ∧ Y n ω = (-1:ℝ)^n * U ω) ∧
      (∀ n ω, X (n+1) ω = X n ω ∧ Y (n+1) ω = -(Y n ω)) ∧
      IsMarkovOnHistories fairBitLaw X ∧ IsMarkovOnHistories fairBitLaw Y ∧
      (∀ n ω, X n ω + Y n ω = if Even n then 2*U ω else 0) ∧
      ¬ IsMarkovOnHistories fairBitLaw (fun n ω => X n ω + Y n ω) := by
  let X := frozenBit
  let Y := alternatingBit
  let S := fun n ω => X n ω + Y n ω
  have negstep (n : ℕ) (ω : Fin 2) : Y (n+1) ω = -(Y n ω) := by
    simp [Y,alternatingBit,pow_succ]
  refine ⟨bitValue,X,Y,fun _ _ => ⟨rfl,rfl⟩,fun n ω => ⟨rfl,negstep n ω⟩,
    deterministic_update_markov_on_histories _ _ (fun _ => measurable_of_countable _) (fun _ => id) (fun _ _ => rfl),
    deterministic_update_markov_on_histories _ _ (fun _ => measurable_of_countable _) (fun _ z => -z) negstep,?_,?_⟩
  · intro n ω
    by_cases h : Even n
    · simp [X,Y,frozenBit,alternatingBit,h,h.neg_one_pow,two_mul]
    · simp [X,Y,frozenBit,alternatingBit,h,(Nat.not_even_iff_odd.mp h).neg_one_pow]
  · let w (c : ℝ) (j : ℕ) := if j=0 then c else 0
    let H (c : ℝ) := sequenceHistoryEvent S (w c) 1
    let A := {ω | S 2 ω = 2}
    have he (c : ℝ) (ω : Fin 2) : ω ∈ H c ↔ S 0 ω = c ∧ S 1 ω = 0 := by
      change (∀ j ≤ 1, S j ω = w c j) ↔ _
      constructor
      · intro h
        exact ⟨h 0 (by decide),h 1 (by decide)⟩
      · rintro ⟨h0,h1⟩ j hj
        interval_cases j <;> assumption
    have hneg : H (-2) = {0} := by
      ext ω
      rw [he]
      fin_cases ω <;> norm_num [S,X,Y,frozenBit,alternatingBit,bitValue]
    have hpos : H 2 = {1} := by
      ext ω
      rw [he]
      fin_cases ω <;> norm_num [S,X,Y,frozenBit,alternatingBit,bitValue]
    have hA : A = {1} := by
      ext ω
      change (S 2 ω = 2) ↔ _
      fin_cases ω <;> norm_num [S,X,Y,frozenBit,alternatingBit,bitValue]
    have mass (b : Fin 2) : fairBitLaw {b} = 1/2 := by
      fin_cases b <;> norm_num [fairBitLaw,Measure.add_apply,Measure.dirac_apply]
    intro h
    have p1 : 0 < fairBitLaw (H (-2)) := by rw [hneg,mass]; norm_num
    have p2 : 0 < fairBitLaw (H 2) := by rw [hpos,mass]; norm_num
    have eqv : fairBitLaw[A | H (-2)] = fairBitLaw[A | H 2] :=
      (h 1 (w (-2)) p1 2).trans (h 1 (w 2) p2 2).symm
    rw [hneg,hpos,hA,cond_apply (measurableSet_singleton _),cond_apply (measurableSet_singleton _),
      Set.inter_self,show ({0} : Set (Fin 2)) ∩ {1} = ∅ by ext b; fin_cases b <;> simp,measure_empty,mul_zero,mass] at eqv
    norm_num at eqv

/-- Addition preserves discrete real martingales on a common filtration. -/
theorem archived_sum_martingales {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℕ m} {X Y : ℕ → Ω → ℝ}
    (hX : Martingale X F P) (hY : Martingale Y F P) : Martingale (X+Y) F P := hX.add hY

end ProSto.Markov
