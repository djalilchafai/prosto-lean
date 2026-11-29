import ProSto.Poisson.CountableExponentialClockIndependence
import ProSto.Poisson.CountableExponentialClockSectionMeasure

/-!
# Reindexing the clocks after excluding the winner candidate

Source: the countable section calculation in the proof of `exp-compet`,
`ch-poisson.tex`, lines 1853–1867. The other indices are the subtype
`{j : ℕ // j ≠ z}`. The explicit skip-index equivalence transports both their
infinite-product law and their independence from the distinguished clock to
a sequence indexed by `ℕ`, as required by the section-integral theorem.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Enumerate the natural numbers other than `z` in their original order. -/
def skipIndexEquiv (z : ℕ) : ℕ ≃ {j : ℕ // j ≠ z} where
  toFun n := ⟨if n < z then n else n + 1, by split_ifs <;> omega⟩
  invFun j := if j.1 < z then j.1 else j.1 - 1
  left_inv n := by
    by_cases hn : n < z <;> simp [hn] <;> omega
  right_inv j := by
    apply Subtype.ext
    by_cases hj : j.1 < z
    · simp [hj]
    · have hj' : z < j.1 := by omega
      have hsub : ¬ j.1 - 1 < z := by omega
      simp [hj, hsub]
      omega

/-- The winning-event section identity for an arbitrary countable independent
family, now with the non-winning clocks explicitly enumerated by `ℕ`. This
transports the product law and independence obtained from `iIndepFun` through
`skipIndexEquiv` before applying the section-integral calculation. -/
theorem countable_clock_winner_event_eq_reindexed_section_lintegral
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (rates : ℕ → ℝ) (V : ℕ → Ω → ℝ)
    (hRates : ∀ i, 0 < rates i)
    (hLaw : ∀ i, HasLaw (V i) (expMeasure (rates i)) P)
    (hMeas : ∀ i, Measurable (V i))
    (hIndep : iIndepFun V P) (z : ℕ) (t : ℝ) :
    P {ω | t ≤ V z ω ∧ ∀ j, j ≠ z → V z ω < V j ω} =
      ∫⁻ x, (if t ≤ x then
        ∏' n, expMeasure (rates ((skipIndexEquiv z n).1)) (Ioi x) else 0)
        ∂expMeasure (rates z) := by
  let e := skipIndexEquiv z
  let otherRates : ℕ → ℝ := fun n => rates (e n).1
  let W : Ω → ℕ → ℝ := fun ω n => V (e n).1 ω
  have hInputs := exponential_clock_exclusion_inputs P rates V hLaw hMeas hIndep z
  let Wsub : Ω → {j : ℕ // j ≠ z} → ℝ := fun ω j => V j.1 ω
  have hWsub : HasLaw Wsub
      (Measure.infinitePi (fun j : {j : ℕ // j ≠ z} => expMeasure (rates j.1))) P := by
    simpa [Wsub] using hInputs.1
  let μNat : ℕ → Measure ℝ := fun n => expMeasure (rates (e n).1)
  letI : ∀ n, IsProbabilityMeasure (μNat n) := fun n =>
    ProbabilityTheory.isProbabilityMeasure_expMeasure (hRates (e n).1)
  let reindex : ({j : ℕ // j ≠ z} → ℝ) → (ℕ → ℝ) := fun y n => y (e n)
  let piReindex := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e.symm
  have hReindexFun : reindex = piReindex := by
    funext y n
    change y (e n) = piReindex y n
    have h := MeasurableEquiv.piCongrLeft_apply_apply e.symm
      (β := fun _ : ℕ => ℝ) y (e n)
    simpa using h.symm
  have hReindexedPath : (fun ω => piReindex (Wsub ω)) = W := by
    funext ω n
    change piReindex (Wsub ω) n = V (e n).1 ω
    rw [← hReindexFun]
  have hReindex : HasLaw reindex (Measure.infinitePi μNat)
      (Measure.infinitePi (fun j : {j : ℕ // j ≠ z} => expMeasure (rates j.1))) := by
    refine ⟨(measurable_pi_iff.mpr fun n => measurable_pi_apply (e n)).aemeasurable, ?_⟩
    rw [hReindexFun]
    simpa [piReindex, μNat] using
      (Measure.infinitePi_map_piCongrLeft (μ := μNat)
        (X := fun _ : ℕ => ℝ) e.symm)
  have hW : HasLaw W (Measure.infinitePi μNat) P := by
    have h := hReindex.comp hWsub
    rw [hReindexFun] at h
    change HasLaw (fun ω => piReindex (Wsub ω)) (Measure.infinitePi μNat) P at h
    rw [hReindexedPath] at h
    exact h
  have hIndepSub : (V z) ⟂ᵢ[P] Wsub := by
    simpa [Wsub] using hInputs.2
  have hIndepW : (V z) ⟂ᵢ[P] W := by
    have h := hIndepSub.comp measurable_id piReindex.measurable
    simpa only [Function.comp_def, Function.id_def, hReindexedPath] using h
  have hEvent : {ω | t ≤ V z ω ∧ ∀ j, j ≠ z → V z ω < V j ω} =
      {ω | t ≤ V z ω ∧ ∀ n, V z ω < W ω n} := by
    ext ω
    constructor
    · rintro ⟨ht, hwin⟩
      refine ⟨ht, fun n => ?_⟩
      exact hwin (e n).1 (e n).2
    · rintro ⟨ht, hseq⟩
      refine ⟨ht, fun j hj => ?_⟩
      let n := e.symm ⟨j, hj⟩
      have hn : e n = ⟨j, hj⟩ := Equiv.apply_symm_apply e ⟨j, hj⟩
      simpa [W, n, hn] using hseq n
  rw [hEvent]
  have hU : HasLaw (V z) (expMeasure (rates z)) P := hLaw z
  simpa [otherRates, μNat] using
    countable_clock_winner_event_eq_section_lintegral P (rates z) otherRates
      (fun n => hRates (e n).1) (V z) W hU hW hIndepW t

end ProSto.Poisson
