import ProSto.Markov.SourceRandomRecursionMarkov
import ProSto.Markov.SourceTransitionKernelDefinition

/-! Repairs for the k1 stages of `ch-markov.tex` (lines 47–52, 133–135,
159–161, 172–173, 192–198, 212–214).

* bridge: a chain satisfying the source definitions (`IsMarkovOnHistories`
  and `IsSourceTimeHomogeneous`) on its own space is an accepted
  `SourceMarkovProcess` with the same measure and trajectory;
* errata (compiled counterexamples) for the literal display of lines 133–135
  and for the literal characterization by `ν` and `ℙ(X₁=·|X₀=·)` at lines
  192–198 / 212–214, with the corrected statements;
* the explicit independence `(X₀,…,Xₙ) ⊥ ε_{n+1}` (lines 159–161);
* the converse of lines 172–173 for homogeneous chains given by the source
  definitions, and for possibly inhomogeneous chains with time-dependent
  `gₙ`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

noncomputable section

namespace ProSto.Markov

section General

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem k1_history_succ (X : ℕ → Ω → E) (x : ℕ → E) (n : ℕ) :
    sequenceHistoryEvent X x (n + 1) =
      sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = x (n + 1)} := by
  ext ω
  change (∀ k ≤ n + 1, X k ω = x k) ↔ (∀ k ≤ n, X k ω = x k) ∧ _
  constructor
  · exact fun h => ⟨fun k hk => h k (Nat.le_succ_of_le hk), h _ le_rfl⟩
  · rintro ⟨h, hl⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hl
    · exact h k (Nat.le_of_lt_succ hlt)

omit [MeasurableSpace Ω] [MeasurableSpace E] in
theorem k1_fin_history_eq (X : ℕ → Ω → E) (n : ℕ) (a : Fin (n + 1) → E) :
    {ω | ∀ i : Fin (n + 1), X i.val ω = a i} =
      sequenceHistoryEvent X (fun k => if h : k < n + 1 then a ⟨k, h⟩ else a 0) n := by
  ext ω
  simp only [sequenceHistoryEvent, mem_ofPred_eq]
  constructor
  · intro h k hk
    have hk' : k < n + 1 := by omega
    simpa [hk'] using h ⟨k, hk'⟩
  · intro h j
    simpa [j.isLt] using h j.val (by omega)

variable [MeasurableSingletonClass E]

theorem k1_history_measurable (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (x : ℕ → E)
    (n : ℕ) : MeasurableSet (sequenceHistoryEvent X x n) := by
  have : sequenceHistoryEvent X x n = ⋂ k ∈ Finset.range (n + 1), X k ⁻¹' {x k} := by
    ext ω; simp [sequenceHistoryEvent]
  rw [this]
  exact Finset.measurableSet_biInter _ fun k _ => (hX k) (measurableSet_singleton _)

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A one-step product rule along histories gives the product formula. -/
theorem k1_prefix_of_step (P : Measure Ω) (X : ℕ → Ω → E) (ν : E → ℝ≥0∞)
    (K : ℕ → E → E → ℝ≥0∞) (h0 : ∀ z, P {ω | X 0 ω = z} = ν z)
    (hstep : ∀ n (x : ℕ → E) y, P (sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = y}) =
      P (sequenceHistoryEvent X x n) * K n (x n) y) (x : ℕ → E) (m : ℕ) :
    P (sequenceHistoryEvent X x m) = ν (x 0) * ∏ k ∈ Finset.range m, K k (x k) (x (k + 1)) := by
  induction m with
  | zero =>
    have : sequenceHistoryEvent X x 0 = {ω | X 0 ω = x 0} := by
      ext ω; simp [sequenceHistoryEvent]
    simp [this, h0]
  | succ m ih => rw [k1_history_succ, hstep, ih, Finset.prod_range_succ, mul_assoc]

/-- Equal history-cylinder probabilities give equal trajectory laws. -/
theorem k1_law_eq_of_history_eq [Countable E] {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (P' : Measure Ω') (Y : ℕ → Ω' → E) (hY : ∀ n, Measurable (Y n))
    (h : ∀ (x : ℕ → E) n, P (sequenceHistoryEvent X x n) = P' (sequenceHistoryEvent Y x n)) :
    P.map (fun ω n => X n ω) = P'.map (fun ω n => Y n ω) := by
  have hmX : Measurable (fun ω n => X n ω) := measurable_pi_iff.mpr hX
  have hmY : Measurable (fun ω n => Y n ω) := measurable_pi_iff.mpr hY
  have hatom (n : ℕ) (q : Fin (n + 1) → E) : MeasurableSet (constructCmPrefixAtom n q) := by
    have : constructCmPrefixAtom n q = ⋂ j : Fin (n + 1), {ω : ℕ → E | ω j.val = q j} := by
      ext ω; simp [constructCmPrefixAtom]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      (measurableSet_singleton (q j)).preimage (measurable_pi_apply j.val)
  have hprefix (n : ℕ) (q : Fin (n + 1) → E) :
      P.map (fun ω n => X n ω) (constructCmPrefixAtom n q) =
        P'.map (fun ω n => Y n ω) (constructCmPrefixAtom n q) := by
    rw [Measure.map_apply hmX (hatom n q), Measure.map_apply hmY (hatom n q)]
    change P {ω | ∀ j : Fin (n + 1), X j.val ω = q j} =
      P' {ω | ∀ j : Fin (n + 1), Y j.val ω = q j}
    rw [k1_fin_history_eq, k1_fin_history_eq]
    exact h _ n
  have hfinite : P.map (fun ω n => X n ω) Set.univ ≠ ⊤ := by
    rw [Measure.map_apply hmX MeasurableSet.univ]; simp
  exact pathMeasure_eq_of_all_finiteCoordinate_marginals _ _ hfinite
    (fun s => map_finiteCoordinates_eq_of_prefixAtom_eq _ _ s hprefix)

theorem k1_tsum_atoms_eq_one [Countable E] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → E) (hf : Measurable f) : ∑' z, P {ω | f ω = z} = 1 := by
  have h := Measure.tsum_indicator_apply_singleton (P.map f) univ MeasurableSet.univ
  simp only [indicator_univ] at h
  have hP : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [measure_univ] at h
  rw [← h]
  exact tsum_congr fun z => by
    rw [Measure.map_apply hf (measurableSet_singleton z)]; rfl

/-- Markov chains in the source sense satisfy the one-step product rule with
any matrix agreeing with `𝐏_{n,n+1}` on charged states. -/
theorem k1_markov_step (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E)
    (hX : ∀ n, Measurable (X n)) (hM : IsMarkovOnHistories P X) (K : ℕ → E → E → ℝ≥0∞)
    (hK : ∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y, sourceTransition P X n x y = K n x y)
    (n : ℕ) (x : ℕ → E) (y : E) :
    P (sequenceHistoryEvent X x n ∩ {ω | X (n + 1) ω = y}) =
      P (sequenceHistoryEvent X x n) * K n (x n) y := by
  by_cases hz : P (sequenceHistoryEvent X x n) = 0
  · rw [hz, zero_mul]; exact measure_mono_null inter_subset_left hz
  · have hsub : sequenceHistoryEvent X x n ⊆ {ω | X n ω = x n} := fun ω hω => hω n le_rfl
    have hc : P {ω | X n ω = x n} ≠ 0 := fun h0 => hz (measure_mono_null hsub h0)
    have hcond := hM n x (pos_iff_ne_zero.mpr hz) y
    rw [cond_apply (k1_history_measurable X hX x n)] at hcond
    rw [← hK n (x n) hc y]
    change _ = _ * P[{ω | X (n + 1) ω = y} | {ω | X n ω = x n}]
    rw [← hcond, ← mul_assoc, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_mul]

/-- Rows of a charged conditional law sum to one. -/
theorem k1_transition_row_sum [Countable E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (n : ℕ) (x : E)
    (hx : P {ω | X n ω = x} ≠ 0) : ∑' y, sourceTransition P X n x y = 1 := by
  have : IsProbabilityMeasure (P[|{ω | X n ω = x}]) := cond_isProbabilityMeasure hx
  exact k1_tsum_atoms_eq_one (P[|{ω | X n ω = x}]) (X (n + 1)) (hX _)

end General

section Bridge

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E]

open Classical in
/-- The kernel of a homogeneous chain: the common value of `𝐏_{n,n+1}(x,·)` at
states charged at some time, `δₓ` at never-charged states. -/
def homogeneousChainKernel (P : Measure Ω) (X : ℕ → Ω → E) (x y : E) : ℝ≥0∞ :=
  if hx : ∃ m, P {ω | X m ω = x} ≠ 0 then sourceTransition P X (Nat.find hx) x y
  else if x = y then 1 else 0

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem homogeneousChainKernel_spec (P : Measure Ω) (X : ℕ → Ω → E)
    (hH : IsSourceTimeHomogeneous P X) (n : ℕ) (x : E) (hn : P {ω | X n ω = x} ≠ 0) (y : E) :
    sourceTransition P X n x y = homogeneousChainKernel P X x y := by
  classical
  have hx : ∃ m, P {ω | X m ω = x} ≠ 0 := ⟨n, hn⟩
  unfold homogeneousChainKernel
  rw [dite_eq_left hx]
  exact hH n _ x hn (Nat.find_spec hx) y

/-- Bridge (repairs B(a) and C(a)): a chain on `(Ω,P)` satisfying the source
Markov definition and homogeneity is an accepted `SourceMarkovProcess` with
the same measure and trajectory, initial law `Loi(X₀)`, and a stochastic
kernel equal to `𝐏_{n,n+1}(x,·)` at every charged `(n,x)`. -/
theorem source_bridge_homogeneous_chain (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (hM : IsMarkovOnHistories P X)
    (hH : IsSourceTimeHomogeneous P X) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = (fun ω n => X n ω) ∧
      S.initialLaw = (fun z => P {ω | X 0 ω = z}) ∧
      S.transition = homogeneousChainKernel P X ∧
      ∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y, S.transition x y = sourceTransition P X n x y := by
  classical
  have hrow : ∀ x, ∑' y, homogeneousChainKernel P X x y = 1 := by
    intro x
    by_cases hx : ∃ m, P {ω | X m ω = x} ≠ 0
    · simp only [homogeneousChainKernel, dite_eq_left hx]
      exact k1_transition_row_sum P X hX _ x (Nat.find_spec hx)
    · simp only [homogeneousChainKernel, dite_eq_right hx]
      rw [tsum_eq_single x (fun y hy => by simp [Ne.symm hy])]; simp
  let S := sourceMarkovProcess_of_markov_condition X hX P inferInstance
    (fun z => P {ω | X 0 ω = z}) (k1_tsum_atoms_eq_one P _ (hX 0))
    (homogeneousChainKernel P X) hrow (fun _ => rfl) (by
      intro n a y hpos
      rw [k1_fin_history_eq] at hpos ⊢
      have e : {ω | (∀ i : Fin (n + 1), X i.val ω = a i) ∧ X (n + 1) ω = y} =
          sequenceHistoryEvent X (fun k => if h : k < n + 1 then a ⟨k, h⟩ else a 0) n ∩
            {ω | X (n + 1) ω = y} := by
        rw [← k1_fin_history_eq]; rfl
      rw [e, k1_markov_step P X hX hM (fun _ => homogeneousChainKernel P X)
        (fun n x hn y => homogeneousChainKernel_spec P X hH n x hn y), mul_comm,
        mul_div_assoc, ENNReal.div_self hpos (measure_ne_top _ _), mul_one]
      simp [Fin.last])
  exact ⟨S, rfl, rfl, rfl, rfl, fun n x hn y =>
    (homogeneousChainKernel_spec P X hH n x hn y).symm⟩

/-- Corrected statement for lines 192–198 (repair C(c)): the law of a
homogeneous chain is determined by `ν = Loi(X₀)` and the homogeneous kernel
`K` (the common value of `𝐏_{n,n+1}` on charged states); in particular it is
determined by `ν` and `ℙ(X₁=·|X₀=·)` when `ν` charges every state. -/
theorem source_cm_characterization_corrected {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (hM : IsMarkovOnHistories P X)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : ℕ → Ω' → E) (hY : ∀ n, Measurable (Y n))
    (hM' : IsMarkovOnHistories P' Y)
    (h0 : ∀ z, P {ω | X 0 ω = z} = P' {ω | Y 0 ω = z}) :
    (∀ K : E → E → ℝ≥0∞,
      (∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y, sourceTransition P X n x y = K x y) →
      (∀ n x, P' {ω | Y n ω = x} ≠ 0 → ∀ y, sourceTransition P' Y n x y = K x y) →
        P.map (fun ω n => X n ω) = P'.map (fun ω n => Y n ω)) ∧
    ((∀ z, P {ω | X 0 ω = z} ≠ 0) → IsSourceTimeHomogeneous P X →
      IsSourceTimeHomogeneous P' Y →
      (∀ x y, sourceTransition P X 0 x y = sourceTransition P' Y 0 x y) →
        P.map (fun ω n => X n ω) = P'.map (fun ω n => Y n ω)) := by
  have main : ∀ K : E → E → ℝ≥0∞,
      (∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y, sourceTransition P X n x y = K x y) →
      (∀ n x, P' {ω | Y n ω = x} ≠ 0 → ∀ y, sourceTransition P' Y n x y = K x y) →
        P.map (fun ω n => X n ω) = P'.map (fun ω n => Y n ω) := by
    intro K hK hK'
    apply k1_law_eq_of_history_eq P X hX P' Y hY
    intro x n
    rw [k1_prefix_of_step P X (fun z => P {ω | X 0 ω = z}) (fun _ => K) (fun _ => rfl)
        (k1_markov_step P X hX hM (fun _ => K) hK) x n,
      k1_prefix_of_step P' Y (fun z => P {ω | X 0 ω = z}) (fun _ => K) (fun z => (h0 z).symm)
        (k1_markov_step P' Y hY hM' (fun _ => K) hK') x n]
  refine ⟨main, fun hfull hH hH' h01 => main (sourceTransition P X 0) ?_ ?_⟩
  · intro n x hn y; exact hH n 0 x hn (hfull x) y
  · intro n x hn y
    have h0' : P' {ω | Y 0 ω = x} ≠ 0 := by rw [← h0]; exact hfull x
    rw [h01]; exact hH' n 0 x hn h0' y

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- Corrected statement for lines 212–214 (repair C, item 2): for a
homogeneous chain, `𝐏_{n,n+1}(x,y) = K(x,y)` with `K` the homogeneous kernel at
every charged `(n,x)`; it equals the time-0 conditional `ℙ(X₁=y|X₀=x)` when
`x` is also charged at time `0`. -/
theorem source_transition_at_corrected (P : Measure Ω) (X : ℕ → Ω → E)
    (hH : IsSourceTimeHomogeneous P X) (n : ℕ) (x : E) (hn : P {ω | X n ω = x} ≠ 0) (y : E) :
    sourceTransition P X n x y = homogeneousChainKernel P X x y ∧
      (P {ω | X 0 ω = x} ≠ 0 → sourceTransition P X n x y = sourceTransition P X 0 x y) :=
  ⟨homogeneousChainKernel_spec P X hH n x hn y, fun h0 => hH n 0 x hn h0 y⟩

end Bridge

section Counterexamples

/-- Deterministic chains on the one-point space. -/
def k1DetPath (step : ℕ → ℕ) (n : ℕ) : ℕ := step^[n] 0

def k1DetProcess (step : ℕ → ℕ) (n : ℕ) (_ : Unit) : ℕ := k1DetPath step n

open Classical in
theorem k1_dirac_unit (S : Set Unit) :
    (Measure.dirac () : Measure Unit) S = if () ∈ S then 1 else 0 := by
  rw [Measure.dirac_apply]; by_cases h : () ∈ S <;> simp [h]

theorem k1_det_transition (step : ℕ → ℕ) (n x y : ℕ) :
    sourceTransition (Measure.dirac ()) (k1DetProcess step) n x y =
      if k1DetPath step n = x then (if step x = y then 1 else 0) else 0 := by
  unfold sourceTransition
  rw [cond_apply (Subsingleton.measurableSet), k1_dirac_unit, k1_dirac_unit]
  simp only [k1DetProcess, mem_ofPred_eq, mem_inter_iff, k1DetPath,
    Function.iterate_succ_apply']
  by_cases h : step^[n] 0 = x
  · subst h; by_cases h2 : step (step^[n] 0) = y <;> simp [h2]
  · simp [h]

theorem k1_det_markov (step : ℕ → ℕ) :
    IsMarkovOnHistories (Measure.dirac ()) (k1DetProcess step) := by
  intro n x hpos y
  have hH : () ∈ sequenceHistoryEvent (k1DetProcess step) x n := by
    by_contra h; rw [k1_dirac_unit, ite_eq_right h] at hpos; exact lt_irrefl _ hpos
  have hN : () ∈ {ω : Unit | k1DetProcess step n ω = x n} := hH n le_rfl
  rw [cond_apply (Subsingleton.measurableSet), cond_apply (Subsingleton.measurableSet),
    k1_dirac_unit, k1_dirac_unit, k1_dirac_unit, k1_dirac_unit, ite_eq_left hH, ite_eq_left hN]
  simp [hH, hN]

theorem k1_det_homogeneous (step : ℕ → ℕ) :
    IsSourceTimeHomogeneous (Measure.dirac ()) (k1DetProcess step) := by
  intro n m x hn hm y
  rw [k1_dirac_unit] at hn hm
  have hn' : k1DetPath step n = x := by by_contra h; simp [k1DetProcess, h] at hn
  have hm' : k1DetPath step m = x := by by_contra h; simp [k1DetProcess, h] at hm
  rw [k1_det_transition, k1_det_transition, ite_eq_left hn', ite_eq_left hm']

/-- Erratum for lines 133–135 (repair A): the literal display
`Loi(X_{n+1}|Xₙ=x) = Loi(X₁|X₀=x)`, required wherever both sides are defined
(both conditioning events charged), does NOT imply homogeneity. The
deterministic Markov chain `0,1,2,1,3,3,3,…` satisfies it but
`𝐏_{1,2}(1,·) = δ₂ ≠ 𝐏_{3,4}(1,·) = δ₃`. -/
def k1DisplayPath : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 1 | _ => 3

def k1DisplayProcess (n : ℕ) (_ : Unit) : ℕ := k1DisplayPath n

theorem source_homogeneous_law_display_literal_counterexample :
    IsMarkovOnHistories (Measure.dirac ()) k1DisplayProcess ∧
    (∀ n (x : ℕ), (Measure.dirac ()) {ω | k1DisplayProcess n ω = x} ≠ 0 →
      (Measure.dirac ()) {ω | k1DisplayProcess 0 ω = x} ≠ 0 →
        ((Measure.dirac ())[|{ω | k1DisplayProcess n ω = x}]).map (k1DisplayProcess (n + 1)) =
          ((Measure.dirac ())[|{ω | k1DisplayProcess 0 ω = x}]).map (k1DisplayProcess 1)) ∧
    ¬ IsSourceTimeHomogeneous (Measure.dirac ()) k1DisplayProcess := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x hpos y
    have hH : () ∈ sequenceHistoryEvent k1DisplayProcess x n := by
      by_contra h; rw [k1_dirac_unit, ite_eq_right h] at hpos; exact lt_irrefl _ hpos
    have hN : () ∈ {ω : Unit | k1DisplayProcess n ω = x n} := hH n le_rfl
    rw [cond_apply (Subsingleton.measurableSet), cond_apply (Subsingleton.measurableSet),
      k1_dirac_unit, k1_dirac_unit, k1_dirac_unit, k1_dirac_unit, ite_eq_left hH, ite_eq_left hN]
    simp [hH, hN]
  · intro n x hn h0
    rw [k1_dirac_unit] at hn h0
    have hx : x = 0 := by
      by_contra h; apply h0; simp [k1DisplayProcess, k1DisplayPath, Ne.symm h]
    subst hx
    have hn0 : n = 0 := by
      by_contra h; apply hn
      rcases n with _ | _ | _ | _ | n <;> simp_all [k1DisplayProcess, k1DisplayPath]
    subst hn0; rfl
  · intro h
    have := h 1 3 1 (by rw [k1_dirac_unit]; simp [k1DisplayProcess, k1DisplayPath])
      (by rw [k1_dirac_unit]; simp [k1DisplayProcess, k1DisplayPath]) 2
    unfold sourceTransition at this
    rw [cond_apply (Subsingleton.measurableSet), cond_apply (Subsingleton.measurableSet)] at this
    simp [k1DisplayProcess, k1DisplayPath] at this

def k1StepA : ℕ → ℕ := fun x => if x = 0 then 1 else 2
def k1StepB : ℕ → ℕ := fun x => if x = 0 then 1 else 1

/-- Erratum for lines 192–198 and 212–214 (repair C(b)): with
`𝐏(x,y) = ℙ(X₁=y|X₀=x)` defined only where `ν` charges `x`, the pair
`(ν,𝐏)` does NOT determine the law of a homogeneous chain. The deterministic
homogeneous chains `0,1,2,2,…` and `0,1,1,1,…` have the same initial law
`δ₀` and the same time-0 conditional kernel, but different laws; and in the
first one `𝐏_{1,2}(1,2) = 1` while the time-0 value `ℙ(X₁=2|X₀=1)` is
undefined (Mathlib: `0`). -/
theorem source_cm_characterization_literal_counterexample :
    IsMarkovOnHistories (Measure.dirac ()) (k1DetProcess k1StepA) ∧
    IsSourceTimeHomogeneous (Measure.dirac ()) (k1DetProcess k1StepA) ∧
    IsMarkovOnHistories (Measure.dirac ()) (k1DetProcess k1StepB) ∧
    IsSourceTimeHomogeneous (Measure.dirac ()) (k1DetProcess k1StepB) ∧
    (∀ z, (Measure.dirac ()) {ω | k1DetProcess k1StepA 0 ω = z} =
      (Measure.dirac ()) {ω | k1DetProcess k1StepB 0 ω = z}) ∧
    (∀ x y, sourceTransition (Measure.dirac ()) (k1DetProcess k1StepA) 0 x y =
      sourceTransition (Measure.dirac ()) (k1DetProcess k1StepB) 0 x y) ∧
    (Measure.dirac ()).map (fun ω n => k1DetProcess k1StepA n ω) ≠
      (Measure.dirac ()).map (fun ω n => k1DetProcess k1StepB n ω) ∧
    sourceTransition (Measure.dirac ()) (k1DetProcess k1StepA) 1 1 2 = 1 ∧
    sourceTransition (Measure.dirac ()) (k1DetProcess k1StepA) 0 1 2 = 0 := by
  refine ⟨k1_det_markov _, k1_det_homogeneous _, k1_det_markov _, k1_det_homogeneous _,
    fun z => rfl, fun x y => ?_, ?_, ?_, ?_⟩
  · rw [k1_det_transition, k1_det_transition]
    by_cases hx : x = 0
    · subst hx; simp [k1DetPath, k1StepA, k1StepB]
    · simp [k1DetPath, Ne.symm hx]
  · intro h
    have hs : MeasurableSet {w : ℕ → ℕ | w 2 = 2} :=
      (measurableSet_singleton 2).preimage (measurable_pi_apply 2)
    have := congrArg (fun μ : Measure (ℕ → ℕ) => μ {w | w 2 = 2}) h
    rw [Measure.map_apply (measurable_of_countable _) hs, Measure.map_apply (measurable_of_countable _) hs,
      k1_dirac_unit, k1_dirac_unit] at this
    simp [k1DetProcess, k1DetPath, k1StepA, k1StepB] at this
  · rw [k1_det_transition]; simp [k1DetPath, k1StepA]
  · rw [k1_det_transition]; simp [k1DetPath]

end Counterexamples

section RecursionRepairs

/-- Lines 159–161 (repair B(c)): `(X₀,…,Xₙ)` is independent of `ε_{n+1}`. -/
theorem source_random_recursion_history_indep {Ω E F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace F] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → E) (ε : ℕ → Ω → F) (g : ℕ → E × F → E)
    (hX0 : Measurable (X 0)) (hg : ∀ n, Measurable (g n)) (hε : ∀ n, Measurable (ε (n + 1)))
    (hrec : ∀ n ω, X (n + 1) ω = g n (X n ω, ε (n + 1) ω))
    (hiid : iIndepFun (fun n => ε (n + 1)) P)
    (h0 : IndepFun (X 0) (fun ω n => ε (n + 1) ω) P) (n : ℕ) :
    IndepFun (fun ω (k : Fin (n + 1)) => X k ω) (ε (n + 1)) P := by
  have hind := recursionPast_indep_next P (X 0) ε hX0 hε hiid h0 n
  rw [IndepFun_iff_Indep] at hind ⊢
  refine indep_of_indep_of_le_left hind ?_
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
    Function.comp_def, iSup_le_iff]
  intro k
  exact (recursion_measurable_past X ε g hg hrec n k (Nat.lt_succ_iff.mp k.isLt)).comap_le

/-- An i.i.d. sequence: the tail `(U_{n+1})` is i.i.d. and independent of `U₀`. -/
theorem k1_uniform_tail_indep {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSpace J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (U : ℕ → Ω → J) (hU : ∀ n, Measurable (U n))
    (hind : iIndepFun U μ) :
    iIndepFun (fun n => U (n + 1)) μ ∧ IndepFun (U 0) (fun ω n => U (n + 1) ω) μ := by
  refine ⟨hind.precomp Nat.succ_injective, ?_⟩
  have hI : iIndep (fun i => MeasurableSpace.comap (U i) inferInstance) μ :=
    (iIndepFun_iff_iIndep _ _ μ).mp hind
  have h := indep_iSup_of_disjoint (fun i => (hU i).comap_le) hI
    (S := ({0} : Set ℕ)) (T := {n | 0 < n})
    (Set.disjoint_left.mpr fun a ha hb => by simp_all)
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le h ?_ ?_
  · exact le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) =>
      MeasurableSpace.comap (U i) inferInstance) 0 rfl
  · simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, iSup_le_iff]
    intro n
    exact le_iSup₂ (f := fun i (_ : i ∈ {n : ℕ | 0 < n}) =>
      MeasurableSpace.comap (U i) inferInstance) (n + 1) (Nat.succ_pos n)

theorem k1_sum_dirac_singleton {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    (c : E → ℝ≥0∞) (z : E) : (Measure.sum fun y => c y • Measure.dirac y) {z} = c z := by
  classical
  rw [Measure.sum_apply _ (measurableSet_singleton z)]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton z), smul_eq_mul]
  rw [tsum_eq_single z]
  · simp
  · intro y hy; simp [Set.indicator, hy]

end RecursionRepairs

section Converse

universe u v
variable {E' : Type u} [Countable E'] [MeasurableSpace E'] [MeasurableSingletonClass E']

/-- Lines 172–173 and 47–49 for chains given by the source definitions
(repair B(a)): every homogeneous Markov chain `(Ω,P,X)` (source definition +
homogeneity) is, in law, a random recursion `X'₀=f(U₀)`,
`X'_{n+1}=g(X'ₙ,U_{n+1})` driven by i.i.d. uniforms. -/
theorem source_homogeneous_chain_is_random_recursion {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P : Measure Ω₀) [IsProbabilityMeasure P] (X : ℕ → Ω₀ → E') (hX : ∀ n, Measurable (X n))
    (hM : IsMarkovOnHistories P X) (hH : IsSourceTimeHomogeneous P X) :
    ∃ (f : ↑unitInterval → E') (g : E' × ↑unitInterval → E'), Measurable f ∧ Measurable g ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : ℕ → Ω → ↑unitInterval),
        (∀ n, Measurable (U n)) → iIndepFun U μ →
        (∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) →
        ∃ X' : ℕ → Ω → E', (∀ ω, X' 0 ω = f (U 0 ω)) ∧
          (∀ n ω, X' (n + 1) ω = g (X' n ω, U (n + 1) ω)) ∧
          μ.map (fun ω n => X' n ω) = P.map (fun ω n => X n ω) := by
  obtain ⟨S, hSμ, hSX, -, -, -⟩ := source_bridge_homogeneous_chain P X hX hM hH
  obtain ⟨f, g, hf, hg, hall, -⟩ := source_markov_chain_is_random_recursion.{u, v} S
  refine ⟨f, g, hf, hg, fun Ω _ μ _ U hU hind hlaw => ?_⟩
  obtain ⟨X', h0, hs, hlawX⟩ := hall Ω μ U hU hind hlaw
  refine ⟨X', h0, hs, ?_⟩
  rw [hlawX, hSμ, hSX]

open Classical in
/-- The time-`n` transition matrix of a possibly inhomogeneous chain: the
conditional law at charged states, `δₓ` elsewhere. -/
def inhomogeneousChainKernel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → E') (n : ℕ) (x y : E') : ℝ≥0∞ :=
  if P {ω | X n ω = x} ≠ 0 then sourceTransition P X n x y else if x = y then 1 else 0

/-- Lines 172–173 for possibly inhomogeneous chains (repair B(b); the example
precedes the "homogeneous by default" convention of lines 185–186): every
chain satisfying the source definition `df:markov` is, in law, a random
recursion `X'₀ = f(U₀)`, `X'_{n+1} = gₙ(X'ₙ, U_{n+1})` with measurable `f, gₙ`
depending only on the chain, for every i.i.d. uniform sequence `U`. -/
theorem source_markov_chain_is_random_recursion_inhomogeneous {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (P : Measure Ω₀) [IsProbabilityMeasure P] (X : ℕ → Ω₀ → E')
    (hX : ∀ n, Measurable (X n)) (hM : IsMarkovOnHistories P X) :
    ∃ (f : ↑unitInterval → E') (g : ℕ → E' × ↑unitInterval → E'), Measurable f ∧
      (∀ n, Measurable (g n)) ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (U : ℕ → Ω → ↑unitInterval),
        (∀ n, Measurable (U n)) → iIndepFun U μ →
        (∀ n, HasLaw (U n) (volume : Measure ↑unitInterval) μ) →
        ∃ X' : ℕ → Ω → E', (∀ ω, X' 0 ω = f (U 0 ω)) ∧
          (∀ n ω, X' (n + 1) ω = g n (X' n ω, U (n + 1) ω)) ∧
          μ.map (fun ω n => X' n ω) = P.map (fun ω n => X n ω) := by
  classical
  let ν : E' → ℝ≥0∞ := fun z => P {ω | X 0 ω = z}
  have hν : ∑' z, ν z = 1 := k1_tsum_atoms_eq_one P _ (hX 0)
  let K := inhomogeneousChainKernel P X
  have hK : ∀ n x, ∑' y, K n x y = 1 := by
    intro n x
    by_cases hx : P {ω | X n ω = x} ≠ 0
    · simp only [K, inhomogeneousChainKernel, ite_eq_left hx]
      exact k1_transition_row_sum P X hX n x hx
    · simp only [K, inhomogeneousChainKernel, ite_eq_right hx]
      rw [tsum_eq_single x (fun y hy => by simp [Ne.symm hy])]; simp
  have hKspec : ∀ n x, P {ω | X n ω = x} ≠ 0 → ∀ y, sourceTransition P X n x y = K n x y := by
    intro n x hx y; simp [K, inhomogeneousChainKernel, hx]
  have hs : ∃ x, 0 < ν x := by
    by_contra h
    push Not at h
    have hz : ∀ x, ν x = 0 := fun x => le_antisymm (h x) bot_le
    simp [hz] at hν
  let d := Classical.choose hs
  let f : ↑unitInterval → E' := constructCmTransitionSamplerOnE (fun _ => ν) (fun _ => hν) d d
  let g : ℕ → E' × ↑unitInterval → E' := fun n z =>
    constructCmTransitionSamplerOnE (K n) (hK n) d z.1 z.2
  have hf : Measurable f :=
    (measurable_constructCmTransitionSamplerOnE_joint (fun _ => ν) (fun _ => hν) d).comp
      (measurable_const.prodMk measurable_id : Measurable fun u : ↑unitInterval => (d, u))
  have hg : ∀ n, Measurable (g n) := fun n =>
    measurable_constructCmTransitionSamplerOnE_joint (K n) (hK n) d
  refine ⟨f, g, hf, hg, fun Ω _ μ _ U hU hind hlaw => ?_⟩
  let X' : ℕ → Ω → E' := fun n ω =>
    Nat.rec (motive := fun _ => E') (f (U 0 ω)) (fun k x => g k (x, U (k + 1) ω)) n
  have hrec : ∀ n ω, X' (n + 1) ω = g n (X' n ω, U (n + 1) ω) := fun _ _ => rfl
  obtain ⟨htail, h0U⟩ := k1_uniform_tail_indep μ U hU hind
  have hX'0 : Measurable (X' 0) := hf.comp (hU 0)
  have h0 : IndepFun (X' 0) (fun ω n => U (n + 1) ω) μ := h0U.comp hf measurable_id
  have hUs : ∀ n, Measurable (U (n + 1)) := fun n => hU (n + 1)
  have hMX' := source_random_recursion_markov μ X' U g hX'0 hg hUs hrec htail h0
  have hindU := recursionPast_indep_next μ (X' 0) U hX'0 hUs htail h0
  have hatomU : ∀ (k : ℕ) (h : E' → ↑unitInterval → E') (hh : Measurable fun z : E' × ↑unitInterval => h z.1 z.2)
      (c : E' → E' → ℝ≥0∞),
      (∀ x, Measure.map (h x) (volume : Measure ↑unitInterval) =
        Measure.sum (fun y => c x y • Measure.dirac y)) →
      ∀ x y, μ {ω | h x (U k ω) = y} = c x y := by
    intro k h hh c hc x y
    have hm : Measurable (h x) :=
      hh.comp (measurable_const.prodMk measurable_id : Measurable fun u : ↑unitInterval => (x, u))
    have : μ {ω | h x (U k ω) = y} = (μ.map (U k)) (h x ⁻¹' {y}) := by
      rw [Measure.map_apply (hU k) (hm (measurableSet_singleton y))]; rfl
    rw [this, (hlaw k).map_eq, ← Measure.map_apply hm (measurableSet_singleton y), hc,
      k1_sum_dirac_singleton]
  refine ⟨X', fun _ => rfl, hrec, ?_⟩
  apply k1_law_eq_of_history_eq μ X' hMX'.1 P X hX
  intro x n
  rw [k1_prefix_of_step μ X' ν K ?_ ?_ x n,
    k1_prefix_of_step P X ν K (fun _ => rfl) (k1_markov_step P X hX hM K hKspec) x n]
  · intro z
    exact hatomU 0 (fun _ u => f u) (hf.comp measurable_snd)
      (fun _ => ν) (fun _ => constructCmTransitionSamplerOnE_map_law (fun _ => ν) (fun _ => hν) d d)
      d z
  · intro m x y
    rw [(source_random_recursion_joint μ X' U g hg hrec hindU m x y).1]
    congr 1
    exact hatomU (m + 1) (fun x u => g m (x, u)) (hg m) (K m)
      (fun x => constructCmTransitionSamplerOnE_map_law (K m) (hK m) d x) (x m) y

end Converse

end ProSto.Markov
