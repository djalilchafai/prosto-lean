import ProSto.Martingales.MandelbrotCascadeAtomBounds
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Equality in the maximal-atom bound forces finite support for a summand.
Only actual product measures and their sections occur in these prerequisites. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def cascadeAtomProductLaw (ν μ : Measure ℝ) : Measure ℝ :=
  (ν.prod μ).map (fun z : ℝ × ℝ => z.1*z.2)

def cascadeAtomAverageLaw (ν : Measure ℝ) : Measure ℝ :=
  (ν.prod ν).map (fun z : ℝ × ℝ => (z.1+z.2)/2)

instance cascadeAtomProductLaw_probability (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (cascadeAtomProductLaw ν μ) := by
  unfold cascadeAtomProductLaw
  infer_instance

instance cascadeAtomAverageLaw_probability (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (cascadeAtomAverageLaw ν) := by
  unfold cascadeAtomAverageLaw
  infer_instance

theorem cascadeAtomProductLaw_singleton_le (ν μ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hν : ∀ᵐ w ∂ν, 0<w) (p : ℝ≥0∞) (hμ : ∀ x : ℝ, μ {x} ≤ p) (x : ℝ) :
    cascadeAtomProductLaw ν μ {x} ≤ p := by
  let S := {z : ℝ × ℝ | z.1*z.2=x}
  have hs : MeasurableSet S := by
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hmap : cascadeAtomProductLaw ν μ {x} = ν.prod μ S := by
    rw [cascadeAtomProductLaw,Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    rfl
  rw [hmap,Measure.prod_apply hs]
  have hf (w : ℝ) (hw : 0<w) : Prod.mk w ⁻¹' S = {x/w} := by
    ext z
    change (w*z=x) ↔ z=x/w
    constructor
    · intro h; apply (eq_div_iff (ne_of_gt hw)).mpr; nlinarith
    · intro h; rw [h]; field_simp
  calc
    _ ≤ ∫⁻ _w, p ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hν] with w hw
      rw [hf w hw]
      exact hμ _
    _ = p := by simp

theorem cascadeAtomAverageLaw_finite_support_of_saturation (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (p : ℝ≥0∞) (hp : p ≠ 0) (hpfin : p ≠ ∞)
    (hν : ∀ x : ℝ, ν {x} ≤ p) (x : ℝ)
    (he : cascadeAtomAverageLaw ν {x}=p) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ᵐ y ∂ν, y ∈ S := by
  let T := {z : ℝ × ℝ | (z.1+z.2)/2=x}
  have hT : MeasurableSet T := by
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  have hf (y : ℝ) : Prod.mk y ⁻¹' T = {2*x-y} := by
    ext z
    change ((y+z)/2=x) ↔ z=2*x-y
    constructor <;> intro h <;> linarith
  have hmap : cascadeAtomAverageLaw ν {x} = ν.prod ν T := by
    rw [cascadeAtomAverageLaw,Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
    rfl
  have hI : (∫⁻ y, ν {2*x-y} ∂ν)=p := by
    rw [hmap,Measure.prod_apply hT] at he
    simpa only [hf] using he
  have hm : Measurable (fun y : ℝ => ν {2*x-y}) := by
    convert measurable_measure_prodMk_left (ν:=ν) hT using 1
    funext y
    rw [hf]
  have hae : (fun y : ℝ => ν {2*x-y}) =ᵐ[ν] (fun _ => p) := by
    apply ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall fun y => hν _)
      (by rwa [hI]) aemeasurable_const
    simpa using hI.symm.le
  let S := {z : ℝ | p ≤ ν {z}}
  refine ⟨(fun z : ℝ => 2*x-z) '' S,
    (cascadeAtomBounds_finite_high_atoms ν p hp).image _,?_⟩
  filter_upwards [hae] with y hy
  refine ⟨2*x-y,?_,?_⟩
  · change p ≤ ν {2*x-y}
    exact hy.ge
  · ring

end ProSto.Martingales
