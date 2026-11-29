import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import Mathlib.Probability.Independence.InfinitePi

/-! Wealth driven by independent coin tosses, stopped at ruin. The first
coordinate of the input is the initial capital, independent of the tosses.
French Markov chapter, lines 1286–1293. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace ProSto.Markov

/-- The outcome 1 wins one euro, and outcome 0 loses one euro. -/
noncomputable def ruinCoinLaw (p : ℝ≥0∞) : Measure ℕ :=
  p • Measure.dirac 1 + (1-p) • Measure.dirac 0

def ruinRound (x b : ℕ) : ℕ :=
  if x = 0 then 0 else if b = 1 then x+1 else x-1

def ruinWealth (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0
  | n+1 => ruinRound (ruinWealth v n) (v (n+1))

/-- A stochastic row at a positive fortune has the two neighboring
masses. The zero row is the absorbing point mass. -/
noncomputable def ruinWalkKernel (p : ℝ≥0∞) (x y : ℕ) : ℝ≥0∞ :=
  if x = 0 then (if y = 0 then 1 else 0) else
    (if y = x+1 then p else 0) + (if y = x-1 then 1-p else 0)

theorem ruinWalkKernel_row_sum (p : ℝ≥0∞) (hp : p ≤ 1) (x : ℕ) :
    ∑' y, ruinWalkKernel p x y = 1 := by
  by_cases hx : x = 0 <;> simp [ruinWalkKernel,hx,ENNReal.tsum_add,hp]

theorem ruinWalkKernel_entries (p : ℝ≥0∞) (x : ℕ) (hx : 0 < x) :
    ruinWalkKernel p 0 0 = 1 ∧ ruinWalkKernel p x (x+1) = p ∧
      ruinWalkKernel p x (x-1) = 1-p ∧
      ∀ y, y ≠ x+1 → y ≠ x-1 → ruinWalkKernel p x y = 0 := by
  have h : x+1 ≠ x-1 := by omega
  refine ⟨rfl,by simp [ruinWalkKernel,hx.ne',h],by simp [ruinWalkKernel,hx.ne',h.symm],?_⟩
  intro y hu hd
  simp [ruinWalkKernel,hx.ne',hu,hd]

theorem ruinWealth_stays_zero (v : ℕ → ℕ) (n : ℕ) (hz : ruinWealth v n = 0) :
    ∀ k, ruinWealth v (n+k) = 0 := by
  intro k
  induction k with
  | zero => exact hz
  | succ k ih => simp [ruinWealth,ih,ruinRound]

private theorem ruinWealth_prefix {v w : ℕ → ℕ} (k : ℕ) (h : ∀ j ≤ k, v j = w j) :
    ruinWealth v k = ruinWealth w k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    rw [ruinWealth,ruinWealth,ih (fun j hj => h j (by omega)),h _ le_rfl]

private theorem ruinCoinLaw_row (p : ℝ≥0∞) (hp : p ≤ 1) (x y : ℕ) :
    ruinCoinLaw p {b | ruinRound x b = y} = ruinWalkKernel p x y := by
  classical
  rw [ruinCoinLaw,Measure.add_apply]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator_apply,
    Pi.one_apply,mem_ofPred_eq]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0 <;> simp [ruinRound,ruinWalkKernel,hy,hp,eq_comm]
  · by_cases hu : y = x+1 <;> by_cases hd : y = x-1 <;>
      simp [ruinRound,ruinWalkKernel,hx,hu,hd,eq_comm]

/-- An arbitrary initial wealth and independent Bernoulli outcomes on their
original space produce a source Markov chain, with the actual wealth trajectory
and the specified transition matrix. -/
theorem ruin_wealth_original_chain {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (p : ℝ≥0∞) (hp : 0 < p) (h1 : p < 1)
    (V : ℕ → Ω → ℕ) (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hl : ∀ j : ℕ, HasLaw (V (j+1)) (ruinCoinLaw p) P) :
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧ S.transition = ruinWalkKernel p ∧
      S.trajectory = (fun ω n => ruinWealth (fun j => V j ω) n) ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω) ∧
      (∀ ω n, S.trajectory ω (n+1) = ruinRound (S.trajectory ω n) (V (n+1) ω)) ∧
      (∀ ω n, S.trajectory ω n = 0 → ∀ k, S.trajectory ω (n+k) = 0) ∧
      0 < ruinWalkKernel p 1 2 ∧ 0 < ruinWalkKernel p 1 0 := by
  classical
  let X := fun n ω => ruinWealth (fun j => V j ω) n
  have hX (n : ℕ) : Measurable (X n) := by
    induction n with
    | zero => exact hm 0
    | succ n ih => exact (measurable_of_countable (fun z : ℕ × ℕ => ruinRound z.1 z.2)).comp (ih.prodMk (hm _))
  let ν := P.map (X 0)
  have hν : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map_iff (hX 0).aemeasurable |>.2 inferInstance
  let S := sourceMarkovProcess_of_markov_condition X hX P inferInstance (fun x => ν {x})
    (probabilityMeasure_atom_sum _ hν) (ruinWalkKernel p) (ruinWalkKernel_row_sum p h1.le)
    (fun x => (Measure.map_apply (hX 0) (measurableSet_singleton x)).symm) (fun n a y hpos => by
      let v (j : ℕ) (u : Finset.range (n+1) → ℕ) := if h : j ∈ Finset.range (n+1) then u ⟨j,h⟩ else 0
      let f := fun (u : Finset.range (n+1) → ℕ) (i : Fin (n+1)) => ruinWealth (fun j => v j u) i.val
      let t : ({n+1} : Finset ℕ) := ⟨n+1,by simp⟩
      have hind := (hi.indepFun_finset (Finset.range (n+1)) {n+1} (by simp) hm).comp
        (measurable_of_countable f) (measurable_pi_apply t)
      have he (ω : Ω) (i : Fin (n+1)) :
          ruinWealth (fun j => v j (fun l => V l ω)) i.val = X i.val ω :=
        ruinWealth_prefix _ (fun j hj => by simp only [v,Finset.mem_range.mpr (show j < n+1 by omega),↓reduceDIte])
      have hind' : IndepFun (fun ω (i : Fin (n+1)) => X i.val ω) (V (n+1)) P := by
        simpa only [f,Function.comp_def,he] using hind
      let B := {b | ruinRound (a (Fin.last n)) b = y}
      have hB := (Set.to_countable B).measurableSet
      have h := hind'.measure_inter_preimage_eq_mul {a} B (measurableSet_singleton a) hB
      rw [← Measure.map_apply (hm _) hB,(hl n).map_eq,ruinCoinLaw_row p h1.le] at h
      have hj : P {ω | (∀ i : Fin (n+1), X i.val ω = a i) ∧ X (n+1) ω = y} =
          P {ω | ∀ i : Fin (n+1), X i.val ω = a i} * ruinWalkKernel p (a (Fin.last n)) y := by
        convert h using 2
        · ext ω
          change (_ ∧ X (n+1) ω = y) ↔ (fun i : Fin (n+1) => X i.val ω) = a ∧ _ ∈ B
          rw [funext_iff]
          exact and_congr_right fun ha => by
            change ruinRound (X n ω) (V (n+1) ω) = y ↔ _
            rw [show X n ω = a (Fin.last n) from ha (Fin.last n)]
            rfl
        · congr 1
          ext ω
          exact funext_iff.symm
      rw [hj,mul_comm,ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)])
  have hk := ruinWalkKernel_entries p 1 (by decide)
  exact ⟨S,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ n hn => ruinWealth_stays_zero _ n hn,
    by simpa only [show ruinWalkKernel p 1 2 = p from hk.2.1] using hp,
    by simpa only [show ruinWalkKernel p 1 0 = 1-p from hk.2.2.1] using tsub_pos_of_lt h1⟩

/-- Every initial distribution is realized independently of the future tosses
on their product space. The two events for every fresh toss have the stated
probabilities, and the path is stopped pointwise when its wealth reaches zero. -/
theorem ruin_wealth_independent_model (p : ℝ≥0∞) (hp : 0 < p) (h1 : p < 1)
    (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∃ S : SourceMarkovProcess (ℕ → ℕ) ℕ, S.transition = ruinWalkKernel p ∧
      S.measure.map (fun w => w 0) = ν ∧ iIndepFun (fun (j : ℕ) (w : ℕ → ℕ) => w j) S.measure ∧
      (∀ j, S.measure {w | w (j+1) = 1} = p ∧ S.measure {w | w (j+1) = 0} = 1-p) ∧
      S.trajectory = ruinWealth ∧ ∀ w n, S.trajectory w n = 0 → ∀ k, S.trajectory w (n+k) = 0 := by
  let μ := fun j : ℕ => if j = 0 then ν else ruinCoinLaw p
  have hcoin : IsProbabilityMeasure (ruinCoinLaw p) := ⟨by simp [ruinCoinLaw,h1.le]⟩
  have (j : ℕ) : IsProbabilityMeasure (μ j) := by
    by_cases hj : j = 0
    · simpa [μ,hj] using (inferInstance : IsProbabilityMeasure ν)
    · simpa [μ,hj] using hcoin
  let P := Measure.infinitePi μ
  have hi : iIndepFun (fun (j : ℕ) (w : ℕ → ℕ) => w j) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hl (n : ℕ) : HasLaw (fun w : ℕ → ℕ => w (n+1)) (ruinCoinLaw p) P := by
    simpa [μ] using (measurePreserving_eval_infinitePi μ (n+1)).hasLaw
  obtain ⟨S,hP,hK,hX,_,_,hstop,_⟩ := ruin_wealth_original_chain P p hp h1
    (fun j w => w j) (fun j => measurable_pi_apply j) hi hl
  refine ⟨S,hK,?_,hP ▸ hi,?_,hX,hstop⟩
  · rw [hP]
    simpa [μ] using (measurePreserving_eval_infinitePi μ 0).map_eq
  · intro j
    have h (k : ℕ) : S.measure {w | w (j+1) = k} = ruinCoinLaw p {k} := by
      rw [hP]
      exact (hl j).measure_eq (measurableSet_singleton k)
    rw [h 1,h 0]
    simp [ruinCoinLaw]

end ProSto.Markov
