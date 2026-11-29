import ProSto.Poisson.SourcePpsCaracProofEnd

/-!
# Repair: differentiability of `t ↦ p_m(t)` on all of `ℝ₊` (ch-poisson.tex 912–918)

Under property (iii), `p_m(t)=P(N_t=m)` has, at every `t ≥ 0` (including the
endpoint `t = 0`), the derivative within `ℝ₊ = Ici 0` given by the ODE
`p'_m = -λ p_m + λ p_{m-1}` (`m ≥ 1`) and `p'_0 = -λ p_0`; at `t = 0` this is
the right derivative. Obtained from the closed form on `ℝ₊` produced by the
accepted quotient/ODE chain.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem source_pps_carac_iii_ode_on_halfline
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hN : ∀ t : ℝ, 0 ≤ t → Measurable (fun ω => N ω t))
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hIII : PpsSourceInfinitesimalBernoulli P N rate) :
    (∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => (P {ω | N ω s = m}).toReal)
        (-rate * (P {ω | N ω t = m}).toReal + rate * (P {ω | N ω t = m-1}).toReal) (Ici 0) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun s => (P {ω | N ω s = 0}).toReal)
        (-rate * (P {ω | N ω t = 0}).toReal) (Ici 0) t) := by
  have hmarg := (source_pps_carac_iii_ode_and_conclusion P N rate hr hN hzero hmono hIII).2.2.2.2.1
  have heq (m : ℕ) : ∀ s ∈ Ici (0 : ℝ), (P {ω | N ω s = m}).toReal = sourcePpsMarginal rate s m :=
    fun s hs => hmarg s hs m
  refine ⟨fun m hm t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    have h := ((sourcePpsMarginal_hasDerivAt_succ rate t k).hasDerivWithinAt (s := Ici 0)).congr_of_mem
      (heq (k+1)) ht
    rw [hmarg t ht (k+1), hmarg t ht (k+1-1)]
    simpa [sourcePpsMarginal] using h
  · have h := ((sourcePpsMarginal_hasDerivAt_zero rate t).hasDerivWithinAt (s := Ici 0)).congr_of_mem
      (heq 0) ht
    rw [hmarg t ht 0]
    simpa [sourcePpsMarginal] using h

end ProSto.Poisson
