import ProSto.Poisson.PpsCharacterizationSourceToPoissonMarginals

/-!
# Finite-dimensional laws of the shifted Poisson process

Source: `ch-poisson.tex:910–915`. The last step of (iv)⇒(iii) applies the
one-time marginal argument to `t ↦ N_(s+t)-N_s`, then uses the independent
increments hypothesis to obtain the joint laws on every finite ordered time
grid. Independence is represented here by `iIndepFun` on each finite ordered
grid, the finite-family content of the source hypothesis.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- The finite-family independent-increments part of the source hypothesis
(iv), stated on an arbitrary nondecreasing grid of nonnegative times. -/
def PpsIndependentIncrementFamilies
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ time : Fin (n + 1) → ℝ,
    (∀ i, 0 ≤ time i) →
    (∀ i : Fin n, time i.castSucc ≤ time i.succ) →
    iIndepFun (fun i : Fin n =>
      fun ω => N ω (time i.succ) - N ω (time i.castSucc)) μ

/-- The shifted counting process at base time `s`. -/
def ppsShiftedCount {Ω : Type*} (N : Ω → ℝ → ℕ)
    (s t : ℝ) (ω : Ω) : ℕ := N ω (s + t) - N ω s

/-- Process-valued form of `ppsShiftedCount`. -/
def ppsShiftedProcess {Ω : Type*} (N : Ω → ℝ → ℕ)
    (s : ℝ) : Ω → ℝ → ℕ := fun ω t => ppsShiftedCount N s t ω

/-- Three ordered points used to extract adjacent independence from the
finite-grid source contract. -/
private def ppsThreeTimeGrid (a b c : ℝ) (i : Fin 3) : ℝ :=
  if i.val = 0 then a else if i.val = 1 then b else c

/-- Finite-family independent increments imply the adjacent two-increment
contract needed by the source convolution calculation. -/
theorem pps_adjacent_independence_of_finite_families
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Ω → ℝ → ℕ)
    (hIndependent : PpsIndependentIncrementFamilies μ N) :
    PpsIndependentAdjacentIncrements μ N := by
  intro a b c ha hab hbc
  let time := ppsThreeTimeGrid a b c
  have hGridNonneg : ∀ i : Fin 3, 0 ≤ time i := by
    intro i
    fin_cases i <;> simp [time, ppsThreeTimeGrid] <;> linarith
  have hGridMono : ∀ i : Fin 2, time i.castSucc ≤ time i.succ := by
    intro i
    fin_cases i <;> simp [time, ppsThreeTimeGrid] <;> assumption
  have h := hIndependent 2 time hGridNonneg hGridMono
  have hPair := h.indepFun (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
  simpa [time, ppsThreeTimeGrid] using hPair

/-- The source independent-increments family property is preserved by
shifting the origin, using path monotonicity to cancel the common prefix. -/
theorem pps_shifted_finite_families_independent
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → N ω a ≤ N ω b)
    (hIndependent : PpsIndependentIncrementFamilies μ N) :
    PpsIndependentIncrementFamilies μ (ppsShiftedProcess N s) := by
  intro n time htimeNonneg htimeMono
  let originalTime : Fin (n + 1) → ℝ := fun i => s + time i
  have hOriginalNonneg : ∀ i, 0 ≤ originalTime i := by
    intro i
    dsimp [originalTime]
    exact add_nonneg hs (htimeNonneg i)
  have hOriginalMono : ∀ i : Fin n,
      originalTime i.castSucc ≤ originalTime i.succ := by
    intro i
    dsimp [originalTime]
    exact add_le_add_right (htimeMono i) s
  have hSource := hIndependent n originalTime hOriginalNonneg hOriginalMono
  apply hSource.congr
  intro i
  filter_upwards [hMonotone] with ω hω
  have hleft : N ω s ≤ N ω (s + time i.castSucc) := by
    apply hω s (s + time i.castSucc) hs
    linarith [htimeNonneg i.castSucc]
  have hright : N ω (s + time i.castSucc) ≤ N ω (s + time i.succ) := by
    apply hω (s + time i.castSucc) (s + time i.succ)
    · linarith [hs, htimeNonneg i.castSucc]
    · exact hOriginalMono i
  dsimp [originalTime] at hleft hright ⊢
  dsimp [ppsShiftedProcess, ppsShiftedCount]
  omega

/-- The shifted process inherits the source zero/one infinitesimal bounds.
Uniformity in the base time is what permits replacing `t` by `s+t`. -/
theorem pps_shifted_first_order_bounds
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) (rate s : ℝ)
    (hs : 0 ≤ s)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → N ω a ≤ N ω b)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    PpsIncrementFirstOrderBounds μ
      (fun t ε ω => ppsShiftedCount N s (t + ε) ω -
        ppsShiftedCount N s t ω) rate := by
  rcases hIV with ⟨hZero, hOne⟩
  refine ⟨?_, ?_⟩
  · intro η hη
    filter_upwards [hZero η hη, self_mem_nhdsWithin] with ε hSmall hεmem
    have hε : 0 < ε := by simpa using hεmem
    intro t ht
    have hShiftEq :
        (fun ω => ppsShiftedCount N s (t + ε) ω -
          ppsShiftedCount N s t ω) =ᵐ[μ]
        (fun ω => N ω (s + t + ε) - N ω (s + t)) := by
      filter_upwards [hMonotone] with ω hω
      have h₁ : N ω s ≤ N ω (s + t) := by
        apply hω s (s + t) hs
        linarith
      have h₂ : N ω (s + t) ≤ N ω (s + t + ε) := by
        apply hω (s + t) (s + t + ε)
        · linarith
        · linarith
      dsimp [ppsShiftedCount]
      rw [show s + (t + ε) = s + t + ε by ring]
      omega
    have hAtom : ppsIncrementZeroProbability μ
        (fun t ε ω => ppsShiftedCount N s (t + ε) ω -
          ppsShiftedCount N s t ω) t ε =
        ppsIncrementZeroProbability μ
          (fun t ε ω => N ω (t + ε) - N ω t) (s + t) ε := by
      unfold ppsIncrementZeroProbability ppsRealIncrementAtomProbability
      congr 1
      apply measure_congr
      filter_upwards [hShiftEq] with ω hω
      rw [hω]
    rw [hAtom]
    exact hSmall (s + t) (add_nonneg hs ht)
  · intro η hη
    filter_upwards [hOne η hη, self_mem_nhdsWithin] with ε hSmall hεmem
    have hε : 0 < ε := by simpa using hεmem
    intro t ht
    have hShiftEq :
        (fun ω => ppsShiftedCount N s (t + ε) ω -
          ppsShiftedCount N s t ω) =ᵐ[μ]
        (fun ω => N ω (s + t + ε) - N ω (s + t)) := by
      filter_upwards [hMonotone] with ω hω
      have h₁ : N ω s ≤ N ω (s + t) := by
        apply hω s (s + t) hs
        linarith
      have h₂ : N ω (s + t) ≤ N ω (s + t + ε) := by
        apply hω (s + t) (s + t + ε)
        · linarith
        · linarith
      dsimp [ppsShiftedCount]
      rw [show s + (t + ε) = s + t + ε by ring]
      omega
    have hAtom : ppsIncrementOneProbability μ
        (fun t ε ω => ppsShiftedCount N s (t + ε) ω -
          ppsShiftedCount N s t ω) t ε =
        ppsIncrementOneProbability μ
          (fun t ε ω => N ω (t + ε) - N ω t) (s + t) ε := by
      unfold ppsIncrementOneProbability ppsRealIncrementAtomProbability
      congr 1
      apply measure_congr
      filter_upwards [hShiftEq] with ω hω
      rw [hω]
    rw [hAtom]
    exact hSmall (s + t) (add_nonneg hs ht)

/-- Every shifted process therefore has the same Poisson one-time marginals.
All source assumptions are transferred explicitly; no stationarity of the
increment law is assumed separately. -/
theorem pps_shifted_count_marginal_law
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (rate s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hNmeas : ∀ u : ℝ, 0 ≤ u → Measurable (fun ω => N ω u))
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → N ω a ≤ N ω b)
    (hIndependent : PpsIndependentIncrementFamilies μ N)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun u ε ω => N ω (u + ε) - N ω u) rate) :
    ∀ k : ℕ,
      (μ {ω | ppsShiftedCount N s t ω = k}).toReal =
        Real.exp (-rate * t) * (rate * t) ^ k / (k.factorial : ℝ) := by
  let Nshift : Ω → ℝ → ℕ := ppsShiftedProcess N s
  have hNshiftMeas : ∀ u, 0 ≤ u → Measurable (fun ω => Nshift ω u) := by
    intro u hu
    dsimp [Nshift, ppsShiftedProcess, ppsShiftedCount]
    exact (hNmeas (s + u) (by linarith)).sub (hNmeas s hs)
  have hNshiftZero : ∀ᵐ ω ∂μ, Nshift ω 0 = 0 := by
    filter_upwards with ω
    simp [Nshift, ppsShiftedProcess, ppsShiftedCount]
  have hShiftMonotone : ∀ᵐ ω ∂μ,
      ∀ u v : ℝ, 0 ≤ u → u ≤ v → Nshift ω u ≤ Nshift ω v := by
    filter_upwards [hMonotone] with ω hω
    intro u v hu huv
    have h₁ := hω s (s + u) hs (by linarith)
    have h₂ := hω (s + u) (s + v) (by linarith) (by linarith)
    dsimp [Nshift, ppsShiftedProcess, ppsShiftedCount]
    exact Nat.sub_le_sub_right h₂ _
  have hShiftIndependent :=
    pps_shifted_finite_families_independent μ N s hs hMonotone hIndependent
  have hAdjacent := pps_adjacent_independence_of_finite_families μ Nshift
    hShiftIndependent
  have hShiftIV := pps_shifted_first_order_bounds μ N rate s hs hMonotone hIV
  have hShiftIV' : PpsIncrementFirstOrderBounds μ
      (fun u ε ω => Nshift ω (u + ε) - Nshift ω u) rate := by
    simpa [Nshift, ppsShiftedProcess] using hShiftIV
  have hFormula := pps_process_has_poisson_marginals μ Nshift rate
    hNshiftMeas hNshiftZero hShiftMonotone hAdjacent hShiftIV'
  intro k
  exact hFormula t ht k

/-- On a finite ordered grid, the joint atom of the increments is the product
of the Poisson atom probabilities. Independence is exactly the finite-family
part of source property (iv); each factor is the shifted one-time law proved
above. -/
theorem pps_finite_ordered_increment_atom_factorization
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (n : ℕ)
    (time : Fin (n + 1) → ℝ) (counts : Fin n → ℕ)
    (htimeNonneg : ∀ i, 0 ≤ time i)
    (htimeMono : ∀ i : Fin n, time i.castSucc ≤ time i.succ)
    (hNmeas : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ s u : ℝ, 0 ≤ s → s ≤ u → N ω s ≤ N ω u)
    (hIndependent : PpsIndependentIncrementFamilies μ N)
    (hIV : PpsIncrementFirstOrderBounds μ
      (fun t ε ω => N ω (t + ε) - N ω t) rate) :
    (μ {ω | ∀ i : Fin n,
      N ω (time i.succ) - N ω (time i.castSucc) = counts i}).toReal =
      ∏ i : Fin n,
        Real.exp (-rate * (time i.succ - time i.castSucc)) *
          (rate * (time i.succ - time i.castSucc)) ^ counts i /
            (counts i).factorial := by
  let increment : Fin n → Ω → ℕ := fun i ω =>
    N ω (time i.succ) - N ω (time i.castSucc)
  have hGridIndependent := hIndependent n time htimeNonneg htimeMono
  have hJoint : μ {ω | ∀ i : Fin n, increment i ω = counts i} =
      ∏ i : Fin n, μ {ω | increment i ω = counts i} := by
    have h := hGridIndependent.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun i => ({counts i} : Set ℕ))
      (by intro i hi; exact measurableSet_singleton _)
    calc
      μ {ω | ∀ i : Fin n, increment i ω = counts i} =
          μ (⋂ i ∈ Finset.univ, increment i ⁻¹' ({counts i} : Set ℕ)) := by
            congr 1
            ext ω
            simp [increment]
      _ = ∏ i ∈ Finset.univ, μ (increment i ⁻¹' ({counts i} : Set ℕ)) := h
      _ = ∏ i : Fin n, μ {ω | increment i ω = counts i} := by
            simp [Set.preimage, increment]
  have hMarginal : ∀ i : Fin n,
      (μ {ω | increment i ω = counts i}).toReal =
        Real.exp (-rate * (time i.succ - time i.castSucc)) *
          (rate * (time i.succ - time i.castSucc)) ^ counts i /
            (counts i).factorial := by
    intro i
    have hDuration : 0 ≤ time i.succ - time i.castSucc := by
      linarith [htimeMono i]
    have hArg : time i.castSucc +
        (time i.succ - time i.castSucc) = time i.succ := by ring
    have h := pps_shifted_count_marginal_law μ N rate
      (time i.castSucc) (time i.succ - time i.castSucc)
      (htimeNonneg i.castSucc) hDuration hNmeas hMonotone hIndependent hIV
      (counts i)
    simpa [increment, ppsShiftedCount, hArg] using h
  rw [hJoint, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i hi
  exact hMarginal i

end ProSto.Poisson
