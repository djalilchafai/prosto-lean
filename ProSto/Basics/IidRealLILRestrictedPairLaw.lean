import Mathlib

/-! Restricted joint law of a fresh driving path and fresh interval.
The path is independent of a larger past containing the interval; the
interval is independent of the smaller past. Rectangle factorization derives
the full product law under every smaller-past event.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_restricted_pair_law {Ω U V : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → U) (Z : Ω → V) (hX : Measurable X) (hZ : Measurable Z)
    (hLX : HasLaw X μ P) (hLZ : HasLaw Z ν P)
    (m₁ m₂ : MeasurableSpace Ω) (hle : m₁ ≤ m₂)
    (hXi : Indep (MeasurableSpace.comap X inferInstance) m₂ P)
    (hZi : Indep (MeasurableSpace.comap Z inferInstance) m₁ P)
    (hZm : Measurable[m₂] Z) (E : Set Ω) (hE : MeasurableSet[m₁] E) :
    @Measure.map Ω (U × V) mΩ inferInstance (fun ω => (X ω, Z ω)) (P.restrict E) = P E • μ.prod ν := by
  haveI : IsFiniteMeasure (P E • μ) := by
    constructor
    simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] using measure_lt_top P E
  rw [← Measure.prod_smul_left]
  symm
  apply Measure.prod_eq
  intro A D hA hD
  rw [Measure.map_apply (hX.prodMk hZ) (hA.prod hD), Measure.restrict_apply
    ((hA.prod hD).preimage (hX.prodMk hZ)), Measure.smul_apply, smul_eq_mul]
  have he : (fun ω => (X ω, Z ω)) ⁻¹' (A ×ˢ D) ∩ E = X ⁻¹' A ∩ (Z ⁻¹' D ∩ E) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_prod]
    tauto
  rw [he]
  have hXm : Measurable[MeasurableSpace.comap X inferInstance] X :=
    measurable_iff_comap_le.mpr le_rfl
  have hZraw : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
    measurable_iff_comap_le.mpr le_rfl
  rw [(Indep_iff _ _ P).mp hXi _ _ (hXm hA) ((hZm hD).inter (hle _ hE)),
    (Indep_iff _ _ P).mp hZi _ _ (hZraw hD) hE]
  have hXA : P (X ⁻¹' A) = μ A := by
    rw [← hLX.map_eq, Measure.map_apply hX hA]
  have hZD : P (Z ⁻¹' D) = ν D := by
    rw [← hLZ.map_eq, Measure.map_apply hZ hD]
  rw [hXA, hZD]
  ring

end ProSto.Basics
