import ProSto.Poisson.PpsCharacterizationConvolutionRecurrence

/-!
# Real-valued finite convolution for the marginal ODE calculation

Source: `ch-poisson.tex:899–904`. This module transports the audited finite
ENNReal convolution identity to the real marginal probabilities used by the
difference quotient. Every event mass is finite because μ is a probability
measure; the transfer keeps the factors and finite sum explicit.
-/

open MeasureTheory
open ProbabilityTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- Real version of the one-time atom probability. -/
def ppsRealCountAtomProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  (μ {ω | N ω t = m}).toReal

/-- Real version of an increment atom probability. -/
def ppsRealIncrementAtomProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (k : ℕ) : ℝ :=
  (μ {ω | delta t ε ω = k}).toReal

/-- The finite convolution theorem in real-valued probability form, obtained
by applying `ENNReal.toReal` to the already proved measure identity. -/
theorem ppsRealCountAtomProbability_add_eq_finite_convolution
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable (delta t ε))
    (hAdd : ∀ ω, N ω (t + ε) = N ω t + delta t ε ω)
    (hIndependentAtoms : ∀ k j : ℕ,
      μ ({ω | delta t ε ω = k} ∩ {ω | N ω t = j}) =
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = j}) :
    ppsRealCountAtomProbability μ N (t + ε) m =
      ∑ k ∈ Finset.range (m + 1),
        ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k) := by
  have h := ppsCountAtomProbability_add_eq_finite_convolution
    μ N (delta t ε) t ε m hN_t hDelta hAdd hIndependentAtoms
  have hEN : μ {ω | N ω (t + ε) = m} =
      ∑ k ∈ Finset.range (m + 1),
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = m - k} := by
    simpa [ppsCountAtomProbability] using h
  have hRealSum :
      (∑ k ∈ Finset.range (m + 1),
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = m - k}).toReal =
      ∑ k ∈ Finset.range (m + 1),
        (μ {ω | delta t ε ω = k}).toReal *
          (μ {ω | N ω t = m - k}).toReal := by
    rw [ENNReal.toReal_sum (fun k hk => by finiteness)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.toReal_mul]
  change (μ {ω | N ω (t + ε) = m}).toReal = _
  rw [hEN, hRealSum]
  simp [ppsRealIncrementAtomProbability, ppsRealCountAtomProbability]

/-- Independence of the two random counts gives the atomwise factorization
used by the finite convolution theorem. -/
theorem ppsRealCountAtomProbability_add_eq_finite_convolution_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable (delta t ε))
    (hAdd : ∀ ω, N ω (t + ε) = N ω t + delta t ε ω)
    (hIndep : IndepFun (delta t ε) (fun ω => N ω t) μ) :
    ppsRealCountAtomProbability μ N (t + ε) m =
      ∑ k ∈ Finset.range (m + 1),
        ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k) := by
  apply ppsRealCountAtomProbability_add_eq_finite_convolution
    μ N delta t ε m hN_t hDelta hAdd
  intro k j
  have h := hIndep.measure_inter_preimage_eq_mul
    ({k} : Set ℕ) ({j} : Set ℕ) (measurableSet_singleton k) (measurableSet_singleton j)
  change μ ((delta t ε) ⁻¹' ({k} : Set ℕ) ∩
      (fun ω => N ω t) ⁻¹' ({j} : Set ℕ)) =
    μ ((delta t ε) ⁻¹' ({k} : Set ℕ)) *
      μ ((fun ω => N ω t) ⁻¹' ({j} : Set ℕ))
  exact h

/-- A.e. trajectory additivity is enough for the finite convolution identity;
the event partition is therefore proved modulo μ-null sets rather than by
silently strengthening the source's path hypothesis to every path. -/
theorem ppsCountAtomProbability_add_eq_finite_convolution_of_ae_add
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable (delta t ε))
    (hAdd : ∀ᵐ ω ∂μ, N ω (t + ε) = N ω t + delta t ε ω)
    (hIndependentAtoms : ∀ k j : ℕ,
      μ ({ω | delta t ε ω = k} ∩ {ω | N ω t = j}) =
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = j}) :
    ppsCountAtomProbability μ N (t + ε) m =
      ∑ k ∈ Finset.range (m + 1),
        μ {ω | delta t ε ω = k} *
          ppsCountAtomProbability μ N t (m - k) := by
  classical
  let I : Finset ℕ := Finset.range (m + 1)
  let A : ℕ → Set Ω := fun k =>
    {ω | delta t ε ω = k} ∩ {ω | N ω t = m - k}
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    dsimp [A]
    exact (measurableSet_eq_fun hDelta measurable_const).inter
      (measurableSet_eq_fun hN_t measurable_const)
  have hDisjoint : Set.PairwiseDisjoint (↑I) A := by
    intro k hk l hl hne
    apply Set.disjoint_left.mpr
    intro ω hωk hωl
    exact hne (hωk.1.symm.trans hωl.1)
  have hUnionAE : {ω | N ω (t + ε) = m} =ᵐ[μ] ⋃ k ∈ I, A k := by
    filter_upwards [hAdd] with ω hAddω
    apply propext
    simp only [Set.mem_iUnion]
    constructor
    · intro hω
      rw [hAddω] at hω
      refine ⟨delta t ε ω, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · refine ⟨rfl, ?_⟩
        have hdecomp : N ω t + delta t ε ω = m := hω
        have hdelta : delta t ε ω ≤ m := by omega
        exact (Nat.sub_eq_iff_eq_add hdelta).2 hdecomp.symm |>.symm
    · rintro ⟨k, hk, hAk⟩
      rw [hAddω, hAk.1, hAk.2]
      have hkle : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      exact Nat.sub_add_cancel hkle
  have hENN : μ {ω | N ω (t + ε) = m} =
      ∑ k ∈ I, μ {ω | delta t ε ω = k} * μ {ω | N ω t = m - k} := by
    rw [MeasureTheory.measure_congr hUnionAE,
      measure_biUnion_finset hDisjoint (by intro k hk; exact hAmeas k)]
    simp only [A]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hIndependentAtoms]
  simpa [ppsCountAtomProbability, I] using hENN

/-- Real convolution from independent counts and a.e. pathwise additivity.
This is the version that matches the source's a.s. monotone-path hypothesis. -/
theorem ppsRealCountAtomProbability_add_eq_finite_convolution_of_ae_add_indepFun
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable (delta t ε))
    (hAdd : ∀ᵐ ω ∂μ, N ω (t + ε) = N ω t + delta t ε ω)
    (hIndep : IndepFun (delta t ε) (fun ω => N ω t) μ) :
    ppsRealCountAtomProbability μ N (t + ε) m =
      ∑ k ∈ Finset.range (m + 1),
        ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k) := by
  have hENN := ppsCountAtomProbability_add_eq_finite_convolution_of_ae_add
    μ N delta t ε m hN_t hDelta hAdd
    (fun k j => by
      have h := hIndep.measure_inter_preimage_eq_mul
        ({k} : Set ℕ) ({j} : Set ℕ) (measurableSet_singleton k)
          (measurableSet_singleton j)
      change μ ((delta t ε) ⁻¹' ({k} : Set ℕ) ∩
          (fun ω => N ω t) ⁻¹' ({j} : Set ℕ)) =
        μ ((delta t ε) ⁻¹' ({k} : Set ℕ)) *
          μ ((fun ω => N ω t) ⁻¹' ({j} : Set ℕ))
      exact h)
  have hRealSum :
      (∑ k ∈ Finset.range (m + 1),
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = m - k}).toReal =
      ∑ k ∈ Finset.range (m + 1),
        (μ {ω | delta t ε ω = k}).toReal *
          (μ {ω | N ω t = m - k}).toReal := by
    rw [ENNReal.toReal_sum (fun k hk => by finiteness)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.toReal_mul]
  have hEN : μ {ω | N ω (t + ε) = m} =
      ∑ k ∈ Finset.range (m + 1),
        μ {ω | delta t ε ω = k} * μ {ω | N ω t = m - k} := by
    simpa [ppsCountAtomProbability] using hENN
  change (μ {ω | N ω (t + ε) = m}).toReal = _
  rw [hEN, hRealSum]
  simp [ppsRealIncrementAtomProbability, ppsRealCountAtomProbability]

end ProSto.Poisson
