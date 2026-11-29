import ProSto.Basics.StableLevyJ1SeparableMeasurable
import Mathlib.MeasureTheory.Constructions.Projective

/-! Actual Borel J1 trajectory laws are determined by finite observation
laws for coordinate-measurable cadlag models. The proof passes through a
separate cylindrical measurable type and the derived measurable map back
to J1; it does not assume a cylindrical=Borel identity or completeness. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

structure StableLevyJ1CylPath where
  val : StableLevyJ1Time → ℝ
  cadlag : IsCadlag val

instance stableLevyJ1CylPath_measurableSpace : MeasurableSpace StableLevyJ1CylPath :=
  MeasurableSpace.comap StableLevyJ1CylPath.val inferInstance

theorem stableLevyJ1CylPath_val_measurable : Measurable StableLevyJ1CylPath.val := comap_measurable _

def stableLevyJ1CylToPath (x : StableLevyJ1CylPath) : StableLevyJ1Path := ⟨x.val,x.cadlag⟩

theorem stableLevyJ1CylToPath_measurable : Measurable stableLevyJ1CylToPath :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => (measurable_pi_apply t).comp stableLevyJ1CylPath_val_measurable)

def stableLevyJ1CylOfPath (x : StableLevyJ1Path) : StableLevyJ1CylPath := ⟨x.val,x.cadlag⟩

theorem stableLevyJ1CylPath_measure_ext (μ ν : Measure StableLevyJ1CylPath)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ I : Finset StableLevyJ1Time,μ.map (fun x => I.restrict x.val) = ν.map (fun x => I.restrict x.val)) : μ = ν := by
  let P : (I : Finset StableLevyJ1Time) → Measure (I → ℝ) := fun I => μ.map (fun x => I.restrict x.val)
  have hI (I : Finset StableLevyJ1Time) : Measurable (I.restrict : (StableLevyJ1Time → ℝ) → (I → ℝ)) :=
    measurable_pi_iff.mpr (fun j => measurable_pi_apply j.val)
  have hμ : IsProjectiveLimit (μ.map StableLevyJ1CylPath.val) P := by
    intro I
    rw [Measure.map_map (hI I) stableLevyJ1CylPath_val_measurable]
    rfl
  have hν : IsProjectiveLimit (ν.map StableLevyJ1CylPath.val) P := by
    intro I
    rw [Measure.map_map (hI I) stableLevyJ1CylPath_val_measurable]
    exact (h I).symm
  letI (I : Finset StableLevyJ1Time) : IsProbabilityMeasure (P I) := by unfold P;infer_instance
  have he := hμ.unique hν
  apply Measure.ext
  intro s hs
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  rw [← Measure.map_apply stableLevyJ1CylPath_val_measurable hS,
    ← Measure.map_apply stableLevyJ1CylPath_val_measurable hS,he]

theorem stableLevyJ1_coordinate_model_law_unique {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : Ω → StableLevyJ1Path) (Y : Ξ → StableLevyJ1Path)
    (hX : ∀ t,Measurable (fun ω => (X ω).val t)) (hY : ∀ t,Measurable (fun ξ => (Y ξ).val t))
    (h : ∀ I : Finset StableLevyJ1Time,P.map (fun ω => I.restrict (X ω).val) = Q.map (fun ξ => I.restrict (Y ξ).val)) :
    P.map X = Q.map Y := by
  let F := stableLevyJ1CylOfPath ∘ X
  let G := stableLevyJ1CylOfPath ∘ Y
  have hF : Measurable F := measurable_comap_iff.mpr (measurable_pi_iff.mpr hX)
  have hG : Measurable G := measurable_comap_iff.mpr (measurable_pi_iff.mpr hY)
  haveI : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure (Q.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hEq : P.map F = Q.map G := by
    apply stableLevyJ1CylPath_measure_ext
    intro I
    have hr : Measurable (fun x : StableLevyJ1CylPath => I.restrict x.val) :=
      measurable_pi_iff.mpr (fun j : I => (measurable_pi_apply j.val).comp stableLevyJ1CylPath_val_measurable)
    rw [Measure.map_map hr hF,Measure.map_map hr hG]
    exact h I
  have hBackF : (P.map F).map stableLevyJ1CylToPath = P.map X := by
    rw [Measure.map_map stableLevyJ1CylToPath_measurable hF]
    rfl
  have hBackG : (Q.map G).map stableLevyJ1CylToPath = Q.map Y := by
    rw [Measure.map_map stableLevyJ1CylToPath_measurable hG]
    rfl
  rw [← hBackF,← hBackG,hEq]

end ProSto.Basics
