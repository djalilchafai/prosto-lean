import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon–Nikodym densities of the rational conditional submeasures

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1014–1043.
For a joint law on `F × ℝ`, this file forms the submeasure
`νᵣ(B) = ρ(B × (-∞, r])`, proves `νᵣ ≤ ν` for the first marginal `ν`, and
uses the Radon–Nikodym derivative to obtain a measurable density taking
values in `[0,1]`. This is only the first measure-theoretic step in the
conditional-kernel construction; no distribution function or kernel is built
here.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The first marginal of a joint measure on `F × ℝ`. -/
noncomputable def jointFirstMarginal (ρ : Measure (F × ℝ)) : Measure F :=
  ρ.map Prod.fst

/-- The submeasure of the first marginal corresponding to the event that the
real coordinate is at most the rational threshold `r`. -/
noncomputable def jointRationalHalfLineSubmeasure
    (ρ : Measure (F × ℝ)) (r : ℚ) : Measure F :=
  (ρ.restrict {p : F × ℝ | p.2 ≤ (r : ℝ)}).map Prod.fst

/-- The measure `νᵣ` is bounded above by the first marginal `ν`. -/
theorem jointRationalHalfLineSubmeasure_le_marginal
    (ρ : Measure (F × ℝ)) (r : ℚ) :
    jointRationalHalfLineSubmeasure ρ r ≤ jointFirstMarginal ρ := by
  unfold jointRationalHalfLineSubmeasure jointFirstMarginal
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

/-- On a measurable set, `νᵣ` agrees with the joint probability of the
corresponding rectangle. -/
theorem jointRationalHalfLineSubmeasure_apply
    (ρ : Measure (F × ℝ)) (r : ℚ) {B : Set F}
    (hB : MeasurableSet B) :
    jointRationalHalfLineSubmeasure ρ r B =
      ρ (B ×ˢ Set.Iic (r : ℝ)) := by
  have hsets :
      (Prod.fst ⁻¹' B) ∩ {p : F × ℝ | p.2 ≤ (r : ℝ)} =
        B ×ˢ Set.Iic (r : ℝ) := by
    ext p
    simp
  rw [jointRationalHalfLineSubmeasure, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB), hsets]

/-- The clipped Radon–Nikodym derivative, which is pointwise valued in `[0,1]`.
Clipping changes the derivative only on a marginal-null set. -/
noncomputable def jointRationalHalfLineDensity
    (ρ : Measure (F × ℝ)) (r : ℚ) : F → ℝ≥0∞ :=
  min ((jointRationalHalfLineSubmeasure ρ r).rnDeriv (jointFirstMarginal ρ)) 1

/-- For each rational threshold, the source's Radon–Nikodym step supplies a
measurable density in `[0,1]` whose integral over every measurable `B` equals
`ρ(B × (-∞,r])`.

The joint measure is a probability measure as in the course. The proof uses
the source's order `νᵣ ≤ ν`, finite-measure Radon–Nikodym theorem, and a
null-set modification to make the `[0,1]` range pointwise. -/
theorem exists_jointRationalHalfLineDensity
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (r : ℚ) :
    Measurable (jointRationalHalfLineDensity ρ r) ∧
      (∀ y, jointRationalHalfLineDensity ρ r y ≤ 1) ∧
      ∀ B : Set F, MeasurableSet B →
        ρ (B ×ˢ Set.Iic (r : ℝ)) =
          ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂jointFirstMarginal ρ := by
  let ν : Measure F := jointFirstMarginal ρ
  let νr : Measure F := jointRationalHalfLineSubmeasure ρ r
  have hνr_le : νr ≤ ν := by
    exact jointRationalHalfLineSubmeasure_le_marginal ρ r
  letI : IsFiniteMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  letI : IsFiniteMeasure νr := ⟨by
    calc
      νr Set.univ ≤ ν Set.univ := hνr_le Set.univ
      _ < ∞ := measure_lt_top ν Set.univ⟩
  letI : Measure.HaveLebesgueDecomposition νr ν :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hνr_ac : νr ≪ ν := Measure.absolutelyContinuous_of_le hνr_le
  have hRN_le : νr.rnDeriv ν ≤ᵐ[ν] 1 := Measure.rnDeriv_le_one_of_le hνr_le
  have hDensity_meas : Measurable (jointRationalHalfLineDensity ρ r) := by
    exact (Measure.measurable_rnDeriv νr ν).min measurable_const
  have hDensity_eq :
      jointRationalHalfLineDensity ρ r =ᵐ[ν] νr.rnDeriv ν := by
    filter_upwards [hRN_le] with y hy
    change min (νr.rnDeriv ν y) (1 : ℝ≥0∞) = νr.rnDeriv ν y
    exact min_eq_left hy
  refine ⟨hDensity_meas, ?_, ?_⟩
  · intro y
    exact min_le_right _ _
  · intro B hB
    rw [← jointRationalHalfLineSubmeasure_apply ρ r hB]
    change νr B = ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν
    calc
      νr B = ∫⁻ y in B, νr.rnDeriv ν y ∂ν :=
        (Measure.setLIntegral_rnDeriv' hνr_ac hB).symm
      _ = ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν :=
        setLIntegral_congr_fun_ae hB (hDensity_eq.symm.mono fun y hy _ => hy)

end ProSto.Conditioning
