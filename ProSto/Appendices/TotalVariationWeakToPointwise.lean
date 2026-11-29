import ProSto.Appendices.TotalVariationSetSupremum

/-!
# Bounded-test convergence implies pointwise convergence of masses

Source: `ch-appendices.tex`, Lemma `vtcvl`, implication (i)⇒(ii), lines
114–120 and proof lines 126–128. As in the text, specialize bounded-test
convergence to the indicator of a singleton.

The expectation of a test on a countable discrete space is represented here by
the `countablePairing` tsum; `CountableProbabilityPairing.lean` supplies the
separate bridge from this representation to integrals of discrete measures.
-/

open Filter Topology

namespace ProSto.Appendices

noncomputable section

/-- Convergence of pairings against every bounded real test function. -/
def ConvergesBoundedPairings {α : Type*}
    (μ : α → ℝ) (μn : ℕ → α → ℝ) : Prop :=
  ∀ f : α → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => countablePairing (μn n) f) atTop
      (𝓝 (countablePairing μ f))

/-- Pairing with a singleton indicator extracts the mass at that point. -/
theorem countablePairing_singletonIndicator {α : Type*} [DecidableEq α]
    (μ : α → ℝ) (x : α) :
    countablePairing μ (fun y => if y = x then 1 else 0) = μ x := by
  classical
  unfold countablePairing
  rw [tsum_eq_single x]
  · simp
  · intro y hy
    simp [hy]

/-- The source's test-function argument: convergence against every bounded
test implies convergence of each point mass, by testing the singleton
indicator. -/
theorem boundedPairing_convergence_implies_pointwise
    {α : Type*} (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hweak : ConvergesBoundedPairings μ μn) (x : α) :
    Tendsto (fun n => μn n x) atTop (𝓝 (μ x)) := by
  classical
  have htest := hweak (fun y => if y = x then 1 else 0)
    ⟨1, fun y => by split_ifs <;> norm_num⟩
  have hterm : ∀ n,
      countablePairing (μn n) (fun y => if y = x then 1 else 0) = μn n x :=
    fun n => countablePairing_singletonIndicator (μn n) x
  have hlimit :
      countablePairing μ (fun y => if y = x then 1 else 0) = μ x :=
    countablePairing_singletonIndicator μ x
  simpa only [hterm, hlimit] using htest

end
end ProSto.Appendices
