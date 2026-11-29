import Mathlib

/-!
# Finite convolution recurrence in the proof of `pps-carac`

Source: `ch-poisson.tex:899–904`, implication (iv)⇒(iii). This module proves
the displayed recurrence for the one-time probabilities from the pathwise
decomposition `N(t+ε)=N(t)+ΔN` and independence of the two integer-valued
variables. The atomwise independence and measurability of the three variables
are explicit interfaces; this lemma does not derive independent increments
from property (iv), nor does it solve the subsequent difference equation.
-/

open MeasureTheory

namespace ProSto.Poisson

/-- The one-time atom probability `pₘ(t)=P(N_t=m)`, in `ENNReal`. -/
def ppsCountAtomProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) (t : ℝ) (m : ℕ) : ENNReal :=
  μ {ω | N ω t = m}

/-- The finite convolution recurrence for the count at `t+ε`. The variables
`N_t` and `ΔN` are independent on their integer atoms, and their pathwise sum
is `N_(t+ε)`. Only `k≤m` can contribute to the event that this sum is `m`. -/
theorem ppsCountAtomProbability_add_eq_finite_convolution
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : Ω → ℕ) (t ε : ℝ) (m : ℕ)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable delta)
    (hAdd : ∀ ω, N ω (t + ε) = N ω t + delta ω)
    (hIndependentAtoms : ∀ k j : ℕ,
      μ ({ω | delta ω = k} ∩ {ω | N ω t = j}) =
        μ {ω | delta ω = k} * μ {ω | N ω t = j}) :
    ppsCountAtomProbability μ N (t + ε) m =
      ∑ k ∈ Finset.range (m + 1),
        μ {ω | delta ω = k} *
          ppsCountAtomProbability μ N t (m - k) := by
  classical
  let I : Finset ℕ := Finset.range (m + 1)
  let A : ℕ → Set Ω := fun k => {ω | delta ω = k} ∩ {ω | N ω t = m - k}
  have hAmeas (k : ℕ) : MeasurableSet (A k) := by
    dsimp [A]
    exact (measurableSet_eq_fun hDelta measurable_const).inter
      (measurableSet_eq_fun hN_t measurable_const)
  have hDisjoint : Set.PairwiseDisjoint (↑I) A := by
    intro k hk l hl hne
    apply Set.disjoint_left.mpr
    intro ω hωk hωl
    have hδk : delta ω = k := hωk.1
    have hδl : delta ω = l := hωl.1
    exact hne (hδk.symm.trans hδl)
  have hUnion : {ω | N ω (t + ε) = m} = ⋃ k ∈ I, A k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hω
      refine ⟨delta ω, Finset.mem_range.mpr ?_, ?_⟩
      · rw [hAdd ω] at hω
        omega
      · refine ⟨rfl, ?_⟩
        have hdecomp : N ω t + delta ω = m := by
          simpa [hAdd ω] using hω
        have hdelta : delta ω ≤ m := by omega
        exact (Nat.sub_eq_iff_eq_add hdelta).2 hdecomp.symm |>.symm
    · rintro ⟨k, hk, hAk⟩
      have hkδ := hAk.1
      have hkN := hAk.2
      rw [hAdd ω, hkδ, hkN]
      have hkle : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      exact Nat.sub_add_cancel hkle
  rw [ppsCountAtomProbability, hUnion, measure_biUnion_finset hDisjoint
    (by intro k hk; exact hAmeas k)]
  simp only [A]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hIndependentAtoms]
  rfl

end ProSto.Poisson
