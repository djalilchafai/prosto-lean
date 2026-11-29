import ProSto.Appendices.CountableProbabilityPairing
import ProSto.Appendices.TotalVariationWeakToPointwise

/-!
# Integral convergence implies pointwise convergence of discrete laws

Source: `ch-appendices.tex`, Lemma `vtcvl`, implication (i)⇒(ii), lines
114–120 and proof lines 126–128. This module assembles the source argument
literally: use the singleton indicator as the bounded test, identify its
integral against each discrete law with the mass pairing, then identify that
pairing with the point mass.
-/

open MeasureTheory Filter Topology

namespace ProSto.Appendices

noncomputable section

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable α]

/-- Convergence of integrals against every bounded test for the canonical
discrete probability measures associated with the mass functions. -/
def ConvergesDiscreteLawIntegrals
    (μ : α → ℝ) (μn : ℕ → α → ℝ) : Prop :=
  ∀ f : α → ℝ, (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => ∫ x, f x ∂countableProbabilityMeasure (μn n)) atTop
      (𝓝 (∫ x, f x ∂countableProbabilityMeasure μ))

/-- For probability mass functions on a countable discrete space, convergence
of integrals against every bounded function implies pointwise convergence of
the masses, by testing the indicator of each singleton. -/
theorem discreteIntegralConvergence_implies_pointwise
    (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ : HasSum μ 1)
    (hμn_nonneg : ∀ n x, 0 ≤ μn n x)
    (hμn : ∀ n, HasSum (μn n) 1)
    (hweak : ConvergesDiscreteLawIntegrals μ μn) (x : α) :
    Tendsto (fun n => μn n x) atTop (𝓝 (μ x)) := by
  classical
  let f : α → ℝ := fun y => if y = x then 1 else 0
  have hf : ∃ C : ℝ, ∀ y, |f y| ≤ C := by
    refine ⟨1, ?_⟩
    intro y
    dsimp [f]
    split_ifs <;> norm_num
  have htest := hweak f hf
  have hterm : ∀ n,
      (∫ y, f y ∂countableProbabilityMeasure (μn n)) = μn n x := by
    intro n
    rw [integral_countableProbabilityMeasure_eq_pairing (μn n) f
      (hμn_nonneg n) (hμn n) 1 (by norm_num) (by
        intro y
        dsimp [f]
        split_ifs <;> norm_num)]
    exact countablePairing_singletonIndicator (μn n) x
  have hlimit :
      (∫ y, f y ∂countableProbabilityMeasure μ) = μ x := by
    rw [integral_countableProbabilityMeasure_eq_pairing μ f
      hμ_nonneg hμ 1 (by norm_num) (by
        intro y
        dsimp [f]
        split_ifs <;> norm_num)]
    exact countablePairing_singletonIndicator μ x
  simpa only [hterm, hlimit] using htest

end
end ProSto.Appendices
