import ProSto.Markov.SourceInhomogeneousMarkovHistory
import ProSto.Markov.PeriodReturnKernelClosure

/-! Two-time transition matrices of the original time-inhomogeneous chain,
`ch-markov.tex` lines 331–333. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E]

private theorem split_mass {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    [Countable D] (P : Measure Ω) (W : Ω → D) (hW : Measurable W) (A : Set Ω)
    (hA : MeasurableSet A) :
    P A = ∑' a : D, P (A ∩ {ω | W ω = a}) := by
  have cover : A = ⋃ a : D, A ∩ {ω | W ω = a} := by ext ω; simp
  have hd : Pairwise (Function.onFun Disjoint (fun a : D => A ∩ {ω | W ω = a})) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
  exact (congrArg P cover).trans (measure_iUnion hd (fun a => hA.inter (hW (measurableSet_singleton a))))

/-- Powers with a variable starting time compose the successive one-step
matrices in chronological order. -/
noncomputable def inhomogeneousTransitionProduct [DecidableEq E] (K : ℕ → E → E → ℝ≥0∞) (m : ℕ) :
    ℕ → E → E → ℝ≥0∞
  | 0 => fun x y => if x = y then 1 else 0
  | l + 1 => countableKernelComp (inhomogeneousTransitionProduct K m l) (K (m + l))

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
private theorem product_add [DecidableEq E] (K : ℕ → E → E → ℝ≥0∞) (m i j : ℕ) (x y : E) :
    inhomogeneousTransitionProduct K m (i+j) x y =
      countableKernelComp (inhomogeneousTransitionProduct K m i)
        (inhomogeneousTransitionProduct K (m+i) j) x y := by
  induction j generalizing y with
  | zero => simp [inhomogeneousTransitionProduct, countableKernelComp, mul_ite]
  | succ j ih =>
    simp only [inhomogeneousTransitionProduct, Nat.add_assoc]
    rw [← countableKernelComp_assoc]
    exact tsum_congr fun z => congrArg (· * K (m + (i+j)) z y) (ih z)

variable (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E)

/-- Condition on the present state when it is occupied. At an unoccupied
state choose the unit mass at that state. -/
noncomputable def inhomogeneousOneStep [DecidableEq E] (k : ℕ) (x y : E) : ℝ≥0∞ :=
  if P {ω | X k ω = x} = 0 then (if x = y then 1 else 0)
  else P[{ω | X (k+1) ω = y} | {ω | X k ω = x}]

private theorem joint_next [DecidableEq E] (hX : ∀ t, Measurable (X t))
    (hMarkov : IsMarkovOnHistories P X) {m k : ℕ} (hmk : m ≤ k) (x z y : E) :
    P ({ω | X m ω = x ∧ X k ω = z} ∩ {ω | X (k+1) ω = y}) =
      P {ω | X m ω = x ∧ X k ω = z} * inhomogeneousOneStep P X k z y := by
  let W (ω : Ω) (i : Fin (k+1)) := X i.val ω
  have hW : Measurable W := Measurable.of_eval (fun i : Fin (k+1) => hX i.val)
  let A := {ω | X m ω = x ∧ X k ω = z}
  let B := {ω | X (k+1) ω = y}
  have hA : MeasurableSet A :=
    ((hX m) (measurableSet_singleton x)).inter ((hX k) (measurableSet_singleton z))
  have hB : MeasurableSet B := (hX _) (measurableSet_singleton y)
  change P (A ∩ B) = P A * _
  rw [split_mass P W hW (A ∩ B) (hA.inter hB), split_mass P W hW A hA, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  let C := {ω | W ω = a}
  have hC : MeasurableSet C := hW (measurableSet_singleton a)
  let v (j : ℕ) := if h : j < k+1 then a ⟨j, h⟩ else z
  have cv : sequenceHistoryEvent X v k = C := by
    ext ω
    change (∀ j ≤ k, X j ω = v j) ↔ W ω = a
    constructor
    · intro h
      funext j
      simpa only [W, v, dite_eq_left j.isLt] using h j.val (by omega)
    · intro h j hj
      simpa only [W, v, dite_eq_left (show j < k+1 by omega)] using congrFun h (⟨j, by omega⟩ : Fin (k+1))
  by_cases ha : a ⟨m, by omega⟩ = x ∧ a (Fin.last k) = z
  · have hs : C ⊆ A := by
      intro ω h
      exact ⟨(congrFun h ⟨m, by omega⟩).trans ha.1, (congrFun h (Fin.last k)).trans ha.2⟩
    have hac : A ∩ C = C := Set.inter_eq_right.mpr hs
    change P (A ∩ B ∩ C) = P (A ∩ C) * _
    rw [Set.inter_right_comm, hac]
    by_cases hc : P C = 0
    · simp [hc, measure_mono_null Set.inter_subset_left hc]
    · have hz : P {ω | X k ω = z} ≠ 0 := fun hz =>
        hc (measure_mono_null (fun ω h => (hs h).2) hz)
      have hh : 0 < P (sequenceHistoryEvent X v k) := by rw [cv]; exact pos_iff_ne_zero.mpr hc
      have hv : v k = z := by
        unfold v
        split
        · rename_i hk
          have he : (⟨k, hk⟩ : Fin (k+1)) = Fin.last k := Fin.ext rfl
          exact (congrArg a he).trans ha.2
        · rfl
      have cond := hMarkov k v hh y
      rw [cv, hv] at cond
      simp only [inhomogeneousOneStep, hz, ↓reduceIte]
      rw [← cond, mul_comm]
      exact (cond_mul_eq_inter hC B P).symm
  · have hac : A ∩ C = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨h, hw⟩
      apply ha
      exact ⟨(congrFun hw ⟨m, by omega⟩).symm.trans h.1, (congrFun hw (Fin.last k)).symm.trans h.2⟩
    change P (A ∩ B ∩ C) = P (A ∩ C) * _
    rw [Set.inter_right_comm, hac]
    simp

private theorem joint_product [DecidableEq E] (hX : ∀ t, Measurable (X t))
    (hMarkov : IsMarkovOnHistories P X) (m l : ℕ) (x y : E) :
    P {ω | X m ω = x ∧ X (m + l) ω = y} =
      P {ω | X m ω = x} * inhomogeneousTransitionProduct (inhomogeneousOneStep P X) m l x y := by
  induction l generalizing y with
  | zero =>
    by_cases h : x = y
    · subst y
      simp [inhomogeneousTransitionProduct]
    · have e : {ω | X m ω = x ∧ X (m + 0) ω = y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hxy => h (hxy.1.symm.trans hxy.2)
      rw [e]
      simp [inhomogeneousTransitionProduct, h]
  | succ l ih =>
    let k := m+l
    let A := {ω | X m ω = x ∧ X (k+1) ω = y}
    have hA : MeasurableSet A :=
      ((hX _) (measurableSet_singleton x)).inter ((hX _) (measurableSet_singleton y))
    change P A = P {ω | X m ω = x} * ∑' z,
      inhomogeneousTransitionProduct (inhomogeneousOneStep P X) m l x z * inhomogeneousOneStep P X k z y
    rw [split_mass P (X k) (hX k) A hA, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro z
    have e : A ∩ {ω | X k ω = z} =
        {ω | X m ω = x ∧ X k ω = z} ∩ {ω | X (k+1) ω = y} := by
      ext ω
      exact and_right_comm
    rw [e, joint_next P X hX hMarkov (show m ≤ k by dsimp [k]; omega), ← mul_assoc, ← ih z]

/-- The two-time transition matrix multiplies the time-dependent one-step
matrices, including probability rows at states of zero mass. -/
noncomputable def inhomogeneousTransition [DecidableEq E] (m n : ℕ) : E → E → ℝ≥0∞ :=
  inhomogeneousTransitionProduct (inhomogeneousOneStep P X) m (n-m)

/-- Every two-time row is stochastic, including the zero-duration identity
and the chosen one-step continuation at an unoccupied state. -/
theorem inhomogeneousTransition_row_sum [DecidableEq E] (hX : ∀ t, Measurable (X t))
    (m n : ℕ) (x : E) : ∑' y, inhomogeneousTransition P X m n x y = 1 := by
  have hs (k : ℕ) (z : E) : ∑' y, inhomogeneousOneStep P X k z y = 1 := by
    by_cases hz : P {ω | X k ω = z} = 0
    · simp [inhomogeneousOneStep, hz]
    · have := cond_isProbabilityMeasure (μ := P) hz
      have hsplit := split_mass (P[|{ω | X k ω = z}]) (X (k+1)) (hX _) Set.univ MeasurableSet.univ
      simpa [inhomogeneousOneStep, hz] using hsplit.symm
  unfold inhomogeneousTransition
  generalize n - m = l
  induction l with
  | zero => simp [inhomogeneousTransitionProduct]
  | succ l ih =>
    change (∑' y, ∑' z, inhomogeneousTransitionProduct _ m l x z * inhomogeneousOneStep P X (m+l) z y) = 1
    rw [ENNReal.tsum_comm]
    simpa only [ENNReal.tsum_mul_left, hs, mul_one] using ih

/-- On an inhomogeneous source chain the two-time matrices compose at any
intermediate time. Every occupied row is the actual conditional probability
of the later coordinate given the state of the original process. -/
theorem inhomogeneous_chapman_kolmogorov [DecidableEq E] (hX : ∀ t, Measurable (X t))
    (hMarkov : IsMarkovOnHistories P X) {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    inhomogeneousTransition P X m n =
        countableKernelComp (inhomogeneousTransition P X m k) (inhomogeneousTransition P X k n) ∧
    ∀ x y : E, P {ω | X m ω = x} ≠ 0 →
      inhomogeneousTransition P X m n x y = P[{ω | X n ω = y} | {ω | X m ω = x}] := by
  constructor
  · funext x y
    have h := product_add (inhomogeneousOneStep P X) m (k-m) (n-k) x y
    simpa only [inhomogeneousTransition, show m + (k-m) = k by omega,
      show (k-m) + (n-k) = n-m by omega] using h
  · intro x y hx
    have h := joint_product P X hX hMarkov m (n-m) x y
    rw [show m + (n-m) = n by omega] at h
    have hm : MeasurableSet {ω | X m ω = x} := (hX m) (measurableSet_singleton x)
    rw [cond_apply hm]
    change _ = (P {ω | X m ω = x})⁻¹ * P {ω | X m ω = x ∧ X n ω = y}
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top _ _), one_mul]
    rfl

end ProSto.Markov
