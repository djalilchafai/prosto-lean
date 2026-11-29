import ProSto.Poisson.NonExplosionFiniteHistoryLaplace

/-!
# Unnormalizing the finite-history Laplace identity on an atom

Source: `ch-poisson.tex:1519–1525`. The finite-history calculation is stated
under the normalized restriction to one history atom. This module converts
that conditional integral to the corresponding unnormalized set integral;
when the proposed product is constant on the atom, it gives the per-fiber
integral identity needed by the countable-partition conditional-expectation
lemma. Positivity of the history atom and constancy of the product are
explicit.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Poisson

/-- Convert a conditional expectation under the normalized restriction on a
positive-probability history into an unnormalized integral on that history. -/
theorem setIntegral_eq_measureReal_mul_finiteHistoryIntegral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Set Ω) (hHp : μ H ≠ 0)
    (f : Ω → ℝ) :
    ∫ x in H, f x ∂μ = (μ H).toReal * finiteHistoryIntegral μ H f := by
  have hCond : finiteHistoryIntegral μ H f = (μ H).toReal⁻¹ *
      (∫ x in H, f x ∂μ) := by
    rw [finiteHistoryIntegral, ite_eq_right hHp, finiteHistoryMeasure,
      integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  have hMass : (μ H).toReal ≠ 0 :=
    (ENNReal.toReal_ne_zero).mpr ⟨hHp, measure_ne_top μ H⟩
  calc
    ∫ x in H, f x ∂μ = (μ H).toReal *
        ((μ H).toReal⁻¹ * ∫ x in H, f x ∂μ) := by field_simp [hMass]
    _ = (μ H).toReal * finiteHistoryIntegral μ H f := by rw [← hCond]

/-- A function constant on a measurable history atom has the corresponding
`measureReal`-weighted set integral. -/
theorem setIntegral_eq_measureReal_mul_of_eqOn
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Set Ω) (hHm : MeasurableSet H) (g : Ω → ℝ) (c : ℝ)
    (hConst : ∀ ω ∈ H, g ω = c) :
    ∫ ω in H, g ω ∂μ = μ.real H * c := by
  rw [setIntegral_congr_fun hHm (fun ω hω => hConst ω hω), setIntegral_const,
    smul_eq_mul]

/-- The finite-history conditional transform produces the atom integral
identity when the source's random product is constant on the history. -/
theorem history_atom_laplace_integral_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Set Ω) (hHm : MeasurableSet H) (hHp : μ H ≠ 0)
    (f g : Ω → ℝ) (c : ℝ)
    (hConditional : finiteHistoryIntegral μ H f = c)
    (hConst : ∀ ω ∈ H, g ω = c) :
    ∫ ω in H, f ω ∂μ = ∫ ω in H, g ω ∂μ := by
  rw [setIntegral_eq_measureReal_mul_finiteHistoryIntegral μ H hHp f,
    hConditional]
  rw [setIntegral_eq_measureReal_mul_of_eqOn μ H hHm g c hConst]
  simp [MeasureTheory.measureReal_def]

/-- A null history atom contributes zero to any set integral. -/
theorem setIntegral_eq_zero_of_history_null
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Set Ω) (hH0 : μ H = 0)
    (f : Ω → ℝ) : ∫ x in H, f x ∂μ = 0 := by
  have hRestrict : μ.restrict H = 0 := by
    ext s hs
    rw [Measure.restrict_apply hs]
    apply le_antisymm
    · calc
        μ (s ∩ H) ≤ μ H := measure_mono Set.inter_subset_right
        _ = 0 := hH0
    · exact bot_le
  change ∫ x, f x ∂μ.restrict H = 0
  rw [hRestrict]
  simp

/-- Assemble the finite-history conditional identities, including null
history atoms, into the per-fiber integral premise of the countable partition
lemma. On positive atoms the calculation comes from
`finite_history_explosion_laplace` and the normalization conversion; null
atoms have zero restricted measure. -/
theorem history_atom_integral_eq_of_finiteHistoryIntegrals
    {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (fiber : κ → Set Ω) (hFiberMeas : ∀ i, MeasurableSet (fiber i))
    (f g : Ω → ℝ) (value : κ → ℝ)
    (hConditional : ∀ i, μ (fiber i) ≠ 0 →
      finiteHistoryIntegral μ (fiber i) f = value i)
    (hConst : ∀ i ω, ω ∈ fiber i → g ω = value i) :
    ∀ i, ∫ ω in fiber i, f ω ∂μ = ∫ ω in fiber i, g ω ∂μ := by
  intro i
  by_cases hPos : μ (fiber i) ≠ 0
  · exact history_atom_laplace_integral_eq μ (fiber i) (hFiberMeas i) hPos
      f g (value i) (hConditional i hPos) (hConst i)
  · have hNull : μ (fiber i) = 0 := by simpa using hPos
    calc
      ∫ ω in fiber i, f ω ∂μ = 0 :=
        setIntegral_eq_zero_of_history_null μ (fiber i) hNull f
      _ = ∫ ω in fiber i, g ω ∂μ :=
        (setIntegral_eq_zero_of_history_null μ (fiber i) hNull g).symm

end ProSto.Poisson
