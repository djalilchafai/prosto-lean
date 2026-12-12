import ProSto.Markov.SourceIidCommonLawChain
import ProSto.Markov.SourceReturnProbabilityPositivePassage
import ProSto.Markov.FiniteSetPositiveHit
import ProSto.Markov.CanonicalGeometricVisitLaw

/-! Geometric positive return times of the full-support iid chain,
including the archived atom formula, Markov lines 1019–1023. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] [DecidableEq E]

omit [DecidableEq E] in
private theorem partition_by_coordinate (P : Measure (ℕ → E)) (n : ℕ)
    {A : Set (ℕ → E)} (hm : MeasurableSet A) :
    P A = ∑' z : E, P {w | w ∈ A ∧ w n = z} := by
  have eqn : A = ⋃ z : E, {w | w ∈ A ∧ w n = z} := by ext w; simp
  conv_lhs => rw [eqn]
  apply measure_iUnion
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
  · exact fun z => hm.inter ((measurableSet_singleton z).preimage (measurable_pi_apply n))

omit [DecidableEq E] in
private theorem iid_return_step (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1) (x : E) (n : ℕ) :
    let P := (canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x).measure
    let A := {w | beforeReturnTime (actualFirstReturn x) n w}
    P {w | w ∈ A ∧ w (n+1) = x} = P A * p x := by
  let L := canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x
  let A := {w | beforeReturnTime (actualFirstReturn x) n w}
  change L.measure {w | w ∈ A ∧ w (n+1) = x} = L.measure A * p x
  have hm := measurableSet_before_actualFirstReturn x n
  have hh := sourceChain_actualFirstReturn_step L x (canonicalSourceLawFrom_initial_self _ _ _)
  have hmB : MeasurableSet {w | w ∈ A ∧ w (n+1) = x} := hm.inter ((measurableSet_singleton x).preimage (measurable_pi_apply (n+1)))
  have hmA : MeasurableSet A := hm
  rw [partition_by_coordinate L.measure n hmB,
    partition_by_coordinate L.measure n hmA, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro z
  rw [mul_comm]
  convert hh n z x using 2
  · ext w
    change ((w ∈ A ∧ w (n+1) = x) ∧ w n = z) ↔ (w ∈ A ∧ w n = z ∧ w (n+1) = x)
    tauto
  · rfl
  · rfl

omit [DecidableEq E] in
private theorem iid_return_survival (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1) (x : E) (n : ℕ) :
    (canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x).measure
      {w | beforeReturnTime (actualFirstReturn x) n w} = (1 - p x)^n := by
  let L := canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x
  let : IsProbabilityMeasure L.measure := L.probability
  let A := fun n => {w | beforeReturnTime (actualFirstReturn x) n w}
  change L.measure (A n) = _
  induction n with
  | zero =>
    have : A 0 = univ := by ext w; simp [A, before_actualFirstReturn_iff]
    simp [this]
  | succ n ih =>
    let B := {w | w ∈ A n ∧ w (n+1) = x}
    have hB : MeasurableSet B := (measurableSet_before_actualFirstReturn x n).inter
      ((measurableSet_singleton x).preimage (measurable_pi_apply (n+1)))
    have eqn : A (n+1) = A n \ B := by
      ext w
      simp only [A, B, mem_ofPred_eq, mem_sdiff, before_actualFirstReturn_iff]
      constructor
      · intro h
        exact ⟨fun k hk hkn => h k hk (by omega), fun hh => h (n+1) (by omega) le_rfl hh.2⟩
      · rintro ⟨ha,hb⟩ k hk hkn
        by_cases h : k ≤ n
        · exact ha k hk h
        · have he : k = n+1 := by omega
          exact he ▸ fun hw => hb ⟨ha, hw⟩
    rw [eqn, measure_sdiff (show B ⊆ A n from fun _ h => h.1) hB.nullMeasurableSet (measure_ne_top _ _)]
    have step : L.measure B = L.measure (A n) * p x := iid_return_step p hs x n
    rw [step, ih, pow_succ, ENNReal.mul_sub (fun _ _ => ENNReal.pow_ne_top
      (ENNReal.sub_ne_top ENNReal.one_ne_top)), mul_one]

omit [DecidableEq E] in
/-- The positive return has the geometric mass (1-p)^(n-1)p at each n≥1. -/
theorem iid_positive_return_atom (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1) (x : E) (n : ℕ) (hn : 0 < n) :
    (canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x).measure
      {w | actualPositiveHitTime x w = (n : WithTop ℕ)} = (1-p x)^(n-1)*p x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have eqn : {w | actualPositiveHitTime x w = ((n+1 : ℕ) : WithTop ℕ)} =
      {w | beforeReturnTime (actualFirstReturn x) n w ∧ w (n+1) = x} := by
    ext w
    change actualPositiveHitTime x w = _ ↔ _
    have hh : actualPositiveHitTime x w = ((n+1 : ℕ) : WithTop ℕ) ↔ actualFirstReturn x w = some (n+1) := by
      cases ht : actualFirstReturn x w with
      | none =>
        simp only [actualPositiveHitTime, ht]
        exact ⟨fun h => (WithTop.top_ne_coe h).elim, fun h => by cases h⟩
      | some t =>
        simp only [actualPositiveHitTime, ht]
        exact ⟨fun he => congrArg some (WithTop.coe_inj.mp he), fun he => congrArg (fun k : ℕ => (k : WithTop ℕ)) (Option.some.inj he)⟩
    rw [hh, ← actualFirstPositiveSetHit_singleton, actualFirstPositiveSetHit_eq_some_iff]
    change _ ↔ beforeReturnTime (actualFirstReturn x) n w ∧ _
    rw [before_actualFirstReturn_iff]
    simp only [mem_singleton_iff, Nat.lt_succ_iff, Nat.zero_le, true_and]
    tauto
  rw [eqn]
  exact (iid_return_step p hs x n).trans (by rw [iid_return_survival p hs x n]; simp)

/-- The complete law on positive integers, almost-sure return and reciprocal
mean, including the case of a unit-mass atom. -/
theorem iid_positive_return_distribution_mean (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1)
    (hpos : ∀ y, 0 < p y) (x : E) :
    let K := iidProbabilityKernel p
    let row := iidProbabilityKernel_row_sum p hs
    let P := (canonicalSourceLawFrom K row x).measure
    (∀ n : ℕ, 0 < n → P {w | actualPositiveHitTime x w = (n : WithTop ℕ)} = (1-p x)^(n-1)*p x) ∧
    P {w | actualPositiveHitTime x w < ⊤} = 1 ∧ canonicalMeanReturnTime K row x = 1 / p x := by
  refine ⟨iid_positive_return_atom p hs x, ?_, ?_⟩
  · rw [← returnProbability_finitePositivePassage]
    exact (iid_common_law_recurrent p hs hpos).2 x
  · have hi := irreducible_invariantProbability_positiveRecurrent (iidProbabilityKernel p)
      (iidProbabilityKernel_row_sum p hs) p (iidProbabilityKernel_invariant p hs) hs (iidProbabilityKernel_irreducible p hpos)
    rw [one_div, (hi.2 x).2, inv_inv]

/-- The pushforward law is Mathlib's failure-count geometric measure shifted
up by one to implement the source convention on the positive integers. -/
theorem iid_positive_return_geometric_law (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1)
    (hpos : ∀ y, 0 < p y) (x : E) :
    let param : unitInterval := ⟨(p x).toReal, ENNReal.toReal_nonneg, by
      have hle : p x ≤ 1 := hs ▸ ENNReal.le_tsum x
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle⟩
    let P := (canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum p hs) x).measure
    P.map (actualPositiveHitTime x) =
      (geometricMeasure param).map (fun n : ℕ => ((n+1 : ℕ) : WithTop ℕ)) := by
  intro param P
  let : IsProbabilityMeasure P := (canonicalSourceLawFrom (iidProbabilityKernel p) (iidProbabilityKernel_row_sum p hs) x).probability
  have hle : p x ≤ 1 := hs ▸ ENNReal.le_tsum x
  have hfin : p x ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
  have hp : param ≠ 0 := by
    intro hz
    have he : (p x).toReal = 0 := congrArg Subtype.val hz
    exact (ENNReal.toReal_pos (hpos x).ne' hfin).ne' he
  have mT : Measurable (actualPositiveHitTime x) := (actualPositiveHitTime_isStoppingTime x).measurable'
  let f : ℕ → WithTop ℕ := fun n => ((n+1 : ℕ) : WithTop ℕ)
  have mf : Measurable f := measurable_of_countable f
  apply Measure.ext_of_singleton
  intro t
  rw [Measure.map_apply mT (measurableSet_singleton t), Measure.map_apply mf (measurableSet_singleton t)]
  cases t with
  | top =>
    have empty : f ⁻¹' {⊤} = ∅ := by ext k; exact iff_false_intro WithTop.coe_ne_top
    rw [empty, measure_empty]
    have hcompl : actualPositiveHitTime x ⁻¹' {⊤} = {w | actualPositiveHitTime x w < ⊤}ᶜ := by
      ext w; simp [lt_top_iff_ne_top]
    rw [hcompl, measure_compl (measurableSet_lt mT measurable_const) (measure_ne_top P _)]
    rw [(iid_positive_return_distribution_mean p hs hpos x).2.1]
    simp
  | coe t =>
    cases t with
    | zero =>
      have hzero : actualPositiveHitTime x ⁻¹' {(↑(0:ℕ) : WithTop ℕ)} = ∅ := by
        ext w
        change actualPositiveHitTime x w = _ ↔ False
        apply iff_false_intro
        intro hf
        obtain ⟨k,hk,hk0,_⟩ := (actualPositiveHitTime_le_iff x w 0).mp hf.le
        omega
      have empty : f ⁻¹' {(↑(0:ℕ) : WithTop ℕ)} = ∅ := by
        ext k
        exact iff_false_intro fun he => Nat.succ_ne_zero k (WithTop.coe_inj.mp he)
      change P (actualPositiveHitTime x ⁻¹' {(↑(0:ℕ) : WithTop ℕ)}) = (geometricMeasure param) (f ⁻¹' {(↑(0:ℕ) : WithTop ℕ)})
      rw [hzero, empty, measure_empty, measure_empty]
    | succ n =>
      have fiber : f ⁻¹' {((n+1 : ℕ) : WithTop ℕ)} = {n} := by
        ext k
        change ((k+1 : ℕ) : WithTop ℕ) = ((n+1 : ℕ) : WithTop ℕ) ↔ k = n
        exact WithTop.coe_inj.trans Nat.succ_inj
      change P (actualPositiveHitTime x ⁻¹' {((n+1 : ℕ) : WithTop ℕ)}) = (geometricMeasure param) (f ⁻¹' {((n+1 : ℕ) : WithTop ℕ)})
      rw [fiber, geometricMeasure_singleton hp]
      change P {w | actualPositiveHitTime x w = ((n+1 : ℕ) : WithTop ℕ)} =
        ENNReal.ofReal ((1 - (p x).toReal)^n * (p x).toReal)
      rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr param.2.2) _),
        ENNReal.ofReal_pow (sub_nonneg.mpr param.2.2), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin, ENNReal.ofReal_one]
      exact iid_positive_return_atom p hs x (n+1) (by omega)

end ProSto.Markov
