import ProSto.Brownian.WienerSourceCylinderDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The printed ordinary real heat-kernel rectangle integral. Actual
integrability and normalization follow from the derived probability law. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerCylinderPDFReal {d n : ℕ} (u : Fin n → ℝ≥0) (x : Fin n → Fin d → ℝ) : ℝ :=
  ∏ i : Fin n, sourceWienerHeatKernel d
    (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc)
    (sourceWienerAugmentedPositions x i.succ-sourceWienerAugmentedPositions x i.castSucc)

theorem sourceWienerCylinderDensity_ofReal {d n : ℕ} (u : Fin n → ℝ≥0) (x : Fin n → Fin d → ℝ) :
    sourceWienerCylinderDensity u x=ENNReal.ofReal (sourceWienerCylinderPDFReal u x) :=
  (ENNReal.ofReal_prod_of_nonneg (fun i _ => sourceWienerHeatKernel_nonnegative d _ _)).symm

theorem sourceWienerCylinderDensity_toReal {d n : ℕ} (u : Fin n → ℝ≥0) (x : Fin n → Fin d → ℝ) :
    (sourceWienerCylinderDensity u x).toReal=sourceWienerCylinderPDFReal u x := by
  rw [sourceWienerCylinderDensity_ofReal,ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg (fun i _ => sourceWienerHeatKernel_nonnegative d _ _)

theorem sourceWienerCylinderDensity_measurable {d n : ℕ} (u : Fin n → ℝ≥0) :
    Measurable (sourceWienerCylinderDensity (d := d) u) := by
  have he : sourceWienerCylinderDensity (d := d) u=
      fun x => ∏ i : Fin n, ENNReal.ofReal (sourceWienerHeatKernel d
        (sourceWienerAugmentedTimes u i.succ-sourceWienerAugmentedTimes u i.castSucc)
        ((sourceWienerCumulative d n).symm x i)) := by
    funext x
    apply Finset.prod_congr rfl
    intro i _
    rw [sourceWienerCumulative_inverse_adjacent]
  rw [he]
  exact Finset.measurable_prod _ (fun i _ => (sourceWiener_heat_kernel_measurable d _).comp
    ((measurable_pi_apply i).comp (sourceWienerCumulative d n).symm.measurable))

theorem sourceWienerCylinderPDFReal_integrable {d n : ℕ} (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) :
    Integrable (sourceWienerCylinderPDFReal (d := d) u) volume := by
  have hd := sourceBrownian_positive_position_density (sourceWienerMeasure d) (sourceWienerFiltration d)
    (sourceWienerEvaluation d) (sourceWiener_canonical_Brownian d) u hu hpos
  have hm : Measurable (fun w : SourceWienerPath d => fun i => w (u i)) :=
    Measurable.of_eval (fun i => sourceWienerEvaluation_measurable d (u i))
  haveI : IsProbabilityMeasure (volume.withDensity (sourceWienerCylinderDensity (d := d) u)) := by
    rw [← hd]
    exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hfinite : ∀ᵐ x ∂(volume : Measure (Fin n → Fin d → ℝ)), sourceWienerCylinderDensity u x<∞ :=
    Filter.Eventually.of_forall (fun x => by rw [sourceWienerCylinderDensity_ofReal]; exact ENNReal.ofReal_lt_top)
  have h := (integrable_withDensity_iff_integrable_smul' (sourceWienerCylinderDensity_measurable u) hfinite).mp
    (integrable_const (1 : ℝ))
  simpa only [sourceWienerCylinderDensity_toReal,smul_eq_mul,mul_one] using h

theorem sourceBrownian_heat_cylinder_probability
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (u : Fin n → ℝ≥0)
    (hu : StrictMono u) (hpos : ∀ i, 0<u i) (D : Fin n → Set (Fin d → ℝ))
    (hD : ∀ i, MeasurableSet (D i)) :
    P.real {ω | ∀ i, B (u i) ω∈D i}=
      ∫ x in Set.univ.pi D, sourceWienerCylinderPDFReal u x ∂volume := by
  let V : Ω → Fin n → Fin d → ℝ := fun ω i => B (u i) ω
  have hmV : Measurable V := Measurable.of_eval (fun i => (hB.adapted _).mono (F.le _) le_rfl)
  have hS := MeasurableSet.univ_pi hD
  have hp : V ⁻¹' Set.univ.pi D={ω | ∀ i, B (u i) ω∈D i} := by ext ω; simp [V]
  have hd := sourceBrownian_positive_position_density P F B hB u hu hpos
  have hm := sourceWienerCylinderDensity_measurable (d := d) u
  have hfinite : ∀ᵐ x ∂(volume.restrict (Set.univ.pi D) : Measure (Fin n → Fin d → ℝ)), sourceWienerCylinderDensity u x<∞ :=
    Filter.Eventually.of_forall (fun x => by rw [sourceWienerCylinderDensity_ofReal]; exact ENNReal.ofReal_lt_top)
  calc
    _ = (P.map V).real (Set.univ.pi D) := by rw [map_measureReal_apply hmV hS,hp]
    _ = (volume.withDensity (sourceWienerCylinderDensity u)).real (Set.univ.pi D) := by rw [hd]
    _ = ∫ x in Set.univ.pi D, sourceWienerCylinderPDFReal u x ∂volume := by
      have h := setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hm.aemeasurable.restrict hfinite (fun _ => (1 : ℝ)) hS
      simpa only [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one,
        sourceWienerCylinderDensity_toReal] using h

end ProSto.Brownian
