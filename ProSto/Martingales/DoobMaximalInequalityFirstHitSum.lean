import ProSto.Martingales.DoobMaxFirstHitIntegratedBound

/-!
# Summing the first-hit bounds in Doob's maximal inequality

Source: `ch-martingales.tex`, proof of `doobmaxineq` (i), lines 1547–1552.
The events `{T = k}` are represented by `doobFirstHitAt`. This module proves
their finite disjoint union is exactly the event that the process crosses `r`
by time `n`, sums the integrated bound over `0 ≤ k ≤ n`, and uses
nonnegativity of `X n` for the last inequality. It uses no stopping-time
replacement and does not prove a more general maximal inequality.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The process has crossed level `r` at some index at most `n`. -/
def doobCrossedBy {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ∈ Finset.range (n + 1), r ≤ X j ω}

private theorem first_hit_events_pairwise_disjoint
    {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) :
    Set.PairwiseDisjoint (Finset.range (n + 1)) (doobFirstHitAt X r) := by
  intro k hk l hl hkl
  change Disjoint (doobFirstHitAt X r k) (doobFirstHitAt X r l)
  rw [Set.disjoint_left]
  intro ω hωk hωl
  rcases lt_or_gt_of_ne hkl with hkl | hlk
  · exact (not_lt_of_ge hωk.1) (hωl.2 k (Finset.mem_range.mpr hkl))
  · exact (not_lt_of_ge hωl.1) (hωk.2 l (Finset.mem_range.mpr hlk))

/-- The disjoint union of the first-hit events through time `n` is the event
that some `X j`, `j ≤ n`, reaches the threshold. The earliest such index is
the one represented by `doobFirstHitAt`. -/
theorem doob_first_hit_union_eq_crossedBy
    {Ω : Type*} (X : ℕ → Ω → ℝ) (r : ℝ) (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), doobFirstHitAt X r k) =
      doobCrossedBy X r n := by
  ext ω
  constructor
  · simp only [Set.mem_iUnion]
    rintro ⟨k, hk, hhit⟩
    exact ⟨k, hk, hhit.1⟩
  · intro hcross
    obtain ⟨j, hj, hjcross⟩ := hcross
    have hExists : ∃ k, r ≤ X k ω := ⟨j, hjcross⟩
    let k := Nat.find hExists
    have hkcross : r ≤ X k ω := Nat.find_spec hExists
    have hklej : k ≤ j := Nat.find_min' hExists hjcross
    have hkle : k ≤ n := le_trans hklej (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hfirst : ∀ i ∈ Finset.range k, X i ω < r := by
      intro i hi
      have hilt : i < k := Finset.mem_range.mp hi
      have hnot : ¬ r ≤ X i ω := Nat.find_min hExists hilt
      exact lt_of_not_ge hnot
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    refine Set.mem_iUnion.2 ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkle), ?_⟩
    exact ⟨hkcross, hfirst⟩

/-- The finite first-hit argument in `doobmaxineq` (i): summing over
`0 ≤ k ≤ n` gives the maximal-event bound, and `X n ≥ 0` bounds the truncated
expectation by the full expectation. -/
theorem doob_maximal_event_integral_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXadapted : Adapted ℱ X)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (hXsub : Submartingale X ℱ μ)
    (r : ℝ) (hr : 0 < r) (n : ℕ)
    (hXn : Integrable (X n) μ) :
    r * μ.real (doobCrossedBy X r n) ≤
        ∫ ω, X n ω *
          Set.indicator (doobCrossedBy X r n) (fun _ => (1 : ℝ)) ω ∂μ ∧
      (∫ ω, X n ω *
          Set.indicator (doobCrossedBy X r n) (fun _ => (1 : ℝ)) ω ∂μ) ≤
        ∫ ω, X n ω ∂μ := by
  let s := Finset.range (n + 1)
  let A : ℕ → Set Ω := fun k => doobFirstHitAt X r k
  let U : Set Ω := ⋃ k ∈ s, A k
  let I (k : ℕ) : Ω → ℝ := Set.indicator (A k) (fun _ => (1 : ℝ))
  let IU : Ω → ℝ := Set.indicator U (fun _ => (1 : ℝ))
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    exact (ℱ.le k) (A k) (doob_first_hit_event_measurable ℱ X hXadapted r k)
  have hdisj : Set.PairwiseDisjoint s A := by
    exact first_hit_events_pairwise_disjoint X r n
  have hUeq : U = doobCrossedBy X r n := by
    dsimp [U, s, A]
    exact doob_first_hit_union_eq_crossedBy X r n
  have hUmeas : MeasurableSet U := by
    exact Finset.measurableSet_biUnion s (fun k hk => hAmeas k)
  have hUnionIndicators (ω : Ω) : (∑ k ∈ s, I k ω) = IU ω := by
    simpa [I, IU, U] using
      (Finset.indicator_biUnion_apply s A (f := fun _ => (1 : ℝ)) hdisj ω).symm
  have hIndicatorIntegrable (k : ℕ) :
      Integrable (fun ω => X n ω * I k ω) μ := by
    have hInd : Integrable (Set.indicator (A k) (X n)) μ :=
      hXn.indicator (hAmeas k)
    apply hInd.congr
    filter_upwards with ω
    by_cases hω : ω ∈ A k <;> simp [I, hω]
  have hSumIntegrable :
      Integrable (fun ω => ∑ k ∈ s, X n ω * I k ω) μ := by
    exact integrable_finsetSum s (fun k hk => hIndicatorIntegrable k)
  have hUnionIntegral :
      (∑ k ∈ s, ∫ ω, X n ω * I k ω ∂μ) =
        ∫ ω, X n ω * IU ω ∂μ := by
    calc
      (∑ k ∈ s, ∫ ω, X n ω * I k ω ∂μ) =
          ∫ ω, ∑ k ∈ s, X n ω * I k ω ∂μ := by
        symm
        exact integral_finsetSum s (fun k hk => hIndicatorIntegrable k)
      _ = ∫ ω, X n ω * IU ω ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          change (∑ k ∈ s, X n ω * I k ω) = X n ω * IU ω
          rw [← Finset.mul_sum, hUnionIndicators]
  have hMeasureUnion : μ.real U = ∑ k ∈ s, μ.real (A k) := by
    exact measureReal_biUnion_finset hdisj (fun k hk => hAmeas k)
  have hSumBound :
      r * (∑ k ∈ s, μ.real (A k)) ≤
        ∑ k ∈ s, ∫ ω, X n ω * I k ω ∂μ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    exact doob_first_hit_integrated_bound μ ℱ X hXadapted hXnonneg hXsub r hr k n
      (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hXn
  have hFirst : r * μ.real U ≤ ∫ ω, X n ω * IU ω ∂μ := by
    rw [hMeasureUnion, ← hUnionIntegral]
    exact hSumBound
  have hUnionIntegrable : Integrable (fun ω => X n ω * IU ω) μ := by
    have hInd : Integrable (Set.indicator U (X n)) μ := hXn.indicator hUmeas
    apply hInd.congr
    filter_upwards with ω
    by_cases hω : ω ∈ U <;> simp [IU, hω]
  have hIntegrandLe : (fun ω => X n ω * IU ω) ≤ᵐ[μ] X n := by
    filter_upwards [hXnonneg n] with ω hω
    by_cases hcross : ω ∈ U
    · simp [IU, hcross]
    · simpa [IU, hcross] using hω
  have hSecond :
      (∫ ω, X n ω * IU ω ∂μ) ≤ ∫ ω, X n ω ∂μ :=
    integral_mono_ae hUnionIntegrable hXn hIntegrandLe
  simpa [U, IU, hUeq] using And.intro hFirst hSecond

end ProSto.Martingales
