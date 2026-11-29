import Mathlib

/-! The actual Brownian-past/product-coordinate filtration used for random
intervals. The entire independent auxiliary coordinate is visible at time
zero. Its sigma algebra and adaptation are explicitly constructed.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section
namespace ProSto.Basics

def iidRealLILProductPast {Ω A : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (z : Ω × A) : (Iic t → ℝ) × A := (fun u => B u z.1, z.2)

def iidRealLILProductFiltration {Ω A : Type*} [mΩ : MeasurableSpace Ω]
    [mA : MeasurableSpace A] (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × A)) where
  seq t := MeasurableSpace.comap (iidRealLILProductPast B t) inferInstance
  mono' s t hst := by
    let f : (Iic t → ℝ) × A → (Iic s → ℝ) × A :=
      fun p => (fun u => p.1 ⟨u, u.property.trans hst⟩, p.2)
    have hf : Measurable f :=
      (Measurable.of_eval fun u : Iic s =>
        (measurable_pi_apply (⟨u, u.property.trans hst⟩ : Iic t)).comp measurable_fst).prodMk
        measurable_snd
    have hp : @Measurable (Ω × A) ((Iic t → ℝ) × A)
        (MeasurableSpace.comap (iidRealLILProductPast B t) inferInstance) inferInstance
        (iidRealLILProductPast B t) := measurable_iff_comap_le.mpr le_rfl
    exact measurable_iff_comap_le.mp (hf.comp hp)
  le' t := measurable_iff_comap_le.mp
    ((Measurable.of_eval fun u : Iic t => (hm u).comp measurable_fst).prodMk measurable_snd)

theorem iidRealLILProductFiltration_auxiliary {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable[iidRealLILProductFiltration (A := A) B hm t] (Prod.snd : Ω × A → A) := by
  have hp : Measurable[iidRealLILProductFiltration (A := A) B hm t]
      (iidRealLILProductPast (A := A) B t) := measurable_iff_comap_le.mpr le_rfl
  change Measurable[iidRealLILProductFiltration (A := A) B hm t]
    (Prod.snd ∘ iidRealLILProductPast (A := A) B t)
  exact measurable_snd.comp hp

theorem iidRealLILProductFiltration_adapted {Ω A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable[iidRealLILProductFiltration (A := A) B hm t]
      (fun z : Ω × A => B t z.1) := by
  have hp : Measurable[iidRealLILProductFiltration (A := A) B hm t]
      (iidRealLILProductPast (A := A) B t) := measurable_iff_comap_le.mpr le_rfl
  change Measurable[iidRealLILProductFiltration (A := A) B hm t]
    ((fun p : (Iic t → ℝ) × A => p.1 ⟨t, Set.mem_Iic.mpr le_rfl⟩) ∘
      iidRealLILProductPast (A := A) B t)
  exact ((measurable_pi_apply (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Iic t)).comp measurable_fst).comp hp

end ProSto.Basics
