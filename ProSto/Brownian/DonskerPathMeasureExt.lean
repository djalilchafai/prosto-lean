import ProSto.Brownian.DonskerPathSpace
import Mathlib.MeasureTheory.Constructions.Projective

/-! Uniqueness of probability measures on the actual scalar continuous
path space from all their actual finite evaluation laws. The cylindrical
sigma algebra is identified with the existing compact-open Borel sigma
algebra, without assuming measurability of an image in an uncountable product.
-/
open MeasureTheory ProbabilityTheory Set WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Brownian

def donskerFiniteEvaluation (I : Finset ℝ≥0) (w : C(ℝ≥0, ℝ)) : EuclideanSpace ℝ I :=
  toLp 2 (fun i => w i.val)

theorem donskerFiniteEvaluation_continuous (I : Finset ℝ≥0) : Continuous (donskerFiniteEvaluation I) :=
  (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).comp
    (continuous_pi (fun i => continuous_eval_const i.val))

theorem donsker_continuous_path_measure_ext
    (P Q : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfinite : ∀ I : Finset ℝ≥0, P.map (donskerFiniteEvaluation I) = Q.map (donskerFiniteEvaluation I)) : P=Q := by
  let R : C(ℝ≥0, ℝ) → ℝ≥0 → ℝ := fun w t => w t
  have hR : Measurable R := measurable_pi_iff.mpr (fun t => ContinuousMap.measurable_eval t)
  have hmap : P.map R = Q.map R := by
    apply IsProjectiveLimit.unique (P := fun I => (P.map R).map I.restrict) (fun _ => rfl)
    intro I
    have hI : Measurable (I.restrict : (ℝ≥0 → ℝ) → I → ℝ) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
    have he := congrArg (fun μ : Measure (EuclideanSpace ℝ I) => μ.map WithLp.ofLp) (hfinite I)
    rw [Measure.map_map (by fun_prop) (donskerFiniteEvaluation_continuous I).measurable,
      Measure.map_map (by fun_prop) (donskerFiniteEvaluation_continuous I).measurable] at he
    change (Q.map R).map I.restrict = (P.map R).map I.restrict
    rw [Measure.map_map hI hR, Measure.map_map hI hR]
    exact he.symm
  have hspace : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.comap R inferInstance := by
    rw [donskerPath_cylindrical_eq_borel]
    exact (MeasurableSpace.comap_process_pi (fun (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) => w t)).symm
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap R inferInstance] A := hspace ▸ hA
  obtain ⟨S,hS,hSA⟩ := hA'
  have hh := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ S) hmap
  rw [Measure.map_apply hR hS, Measure.map_apply hR hS, hSA] at hh
  exact hh

end ProSto.Brownian
