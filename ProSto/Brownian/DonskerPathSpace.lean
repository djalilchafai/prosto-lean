import ProSto.Brownian.DonskerPolygonal
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Actual random trajectories for the printed Donsker interpolation. At
`n=0` ordinary real division totalizes the entire trajectory to zero. The
path topology is the existing compact-open topology on continuous maps;
its Borel sigma algebra is proved equal to the cylindrical sigma algebra.
-/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  donskerPolygonal (fun k => X k ω) ((n : ℝ≥0)*t) / Real.sqrt ((n : ℝ)*v)

theorem donskerWalk_continuous {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (ω : Ω) :
    Continuous (fun t => donskerWalk X v n t ω) :=
  ((donskerPolygonal_continuous (fun k => X k ω)).comp
    (continuous_const.mul continuous_id)).div_const _

def donskerPath {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ) (n : ℕ) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t => donskerWalk X v n t ω, donskerWalk_continuous X v n ω⟩

theorem donskerWalk_measurable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (v : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (donskerWalk X v n t) :=
  ((Finset.measurable_sum _ (fun k _ => hm k)).add
    ((hm _).const_mul _)).div_const _

theorem donskerPath_measurable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (v : ℝ) (n : ℕ) : Measurable (donskerPath X v n) :=
  ContinuousMap.measurable_iff_eval.mpr (donskerWalk_measurable X hm v n)

theorem donskerPath_cylindrical_eq_borel :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w t) inferInstance :=
  ContinuousMap.measurableSpace_eq_iSup_comap_eval

def donskerTrajectoryLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (v : ℝ) (n : ℕ) : ProbabilityMeasure C(ℝ≥0, ℝ) :=
  ⟨P.map (donskerPath X v n), (Measure.isProbabilityMeasure_map_iff
    (donskerPath_measurable X hm v n).aemeasurable).mpr inferInstance⟩

theorem donskerWalk_zero_index {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ)
    (t : ℝ≥0) (ω : Ω) : donskerWalk X v 0 t ω = 0 := by
  simp [donskerWalk]

theorem donskerWalk_time_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ)
    (n : ℕ) (ω : Ω) : donskerWalk X v n 0 ω = 0 := by
  simp [donskerWalk, donskerPolygonal]

theorem donskerWalk_formula {Ω : Type*} (X : ℕ → Ω → ℝ) (v : ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    donskerWalk X v n t ω =
      ((∑ k ∈ Finset.range ⌊(n : ℝ)*(t : ℝ)⌋₊, X k ω) +
        ((n : ℝ)*(t : ℝ) - ⌊(n : ℝ)*(t : ℝ)⌋₊) * X ⌊(n : ℝ)*(t : ℝ)⌋₊ ω) /
        Real.sqrt ((n : ℝ)*v) := by
  rfl

end ProSto.Brownian
