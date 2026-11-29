import ProSto.Brownian.BrownianSourceVectorGaussian
import ProSto.Brownian.SourceFilteredBrownian

/-! Actual R^d Brownian models with the literal source filtered-increment
contract. The natural past independence and diagonal Gaussian increment laws
are derived on the product of constructed scalar model spaces. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianSourceVectorFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (BrownianSourceVectorSample d)) :=
  Filtration.natural (brownianSourceVectorModel d)
    (fun t => (brownianSourceVectorModel_measurable d t).stronglyMeasurable)

theorem brownianSourceVectorModel_adapted (d : ℕ) (t : ℝ≥0) :
    Measurable[brownianSourceVectorFiltration d t] (brownianSourceVectorModel d t) := by
  change Measurable[(Filtration.natural (brownianSourceVectorModel d) _) t] _
  rw [Filtration.natural_eq_comap]
  let g : BrownianSourceVectorSample d → Iic t → Fin d → ℝ := fun ω u => brownianSourceVectorModel d u ω
  have hg : Measurable[MeasurableSpace.comap g inferInstance] g := measurable_iff_comap_le.mpr le_rfl
  exact (show Measurable (fun f : Iic t → Fin d → ℝ => f ⟨t, Set.mem_Iic.mpr le_rfl⟩) from
    measurable_pi_apply _).comp hg

theorem brownianSourceVectorModel_zero_ae (d : ℕ) :
    ∀ᵐ ω ∂brownianSourceVectorProbability d, brownianSourceVectorModel d 0 ω = 0 := by
  have hz := brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hi (i : Fin d) : ∀ᵐ ω ∂brownianSourceVectorProbability d, brownianSourceScalarModel 0 (ω i) = 0 :=
    (measurePreserving_eval (fun _ : Fin d => preBrownianNormalProduct) i).quasiMeasurePreserving.ae hz
  filter_upwards [ae_all_iff.mpr hi] with ω hω
  exact funext hω

theorem brownianSourceVectorModel_increment_law (d : ℕ) (s t : ℝ≥0) (hst : s < t) :
    HasLaw (fun ω => brownianSourceVectorModel d t ω-brownianSourceVectorModel d s ω)
      (sourceBrownianGaussian d (t-s)) (brownianSourceVectorProbability d) := by
  have hl := brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.hasLaw_sub t s
  have hv : nndist (t : ℝ) (s : ℝ) = t-s := by
    apply NNReal.eq
    have hR : (s : ℝ) ≤ (t : ℝ) := hst.le
    rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst.le, abs_of_nonneg (sub_nonneg.mpr hR)]
  change HasLaw (fun ω => brownianSourceScalarModel t ω-brownianSourceScalarModel s ω)
    (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) preBrownianNormalProduct at hl
  rw [hv] at hl
  have hm : Measurable (fun ω => brownianSourceScalarModel t ω-brownianSourceScalarModel s ω) :=
    (brownianSourceScalarModel_measurable t).sub (brownianSourceScalarModel_measurable s)
  have : SigmaFinite (preBrownianNormalProduct.map (fun ω => brownianSourceScalarModel t ω-brownianSourceScalarModel s ω)) := by
    rw [hl.map_eq]
    infer_instance
  refine ⟨((brownianSourceVectorModel_measurable d t).sub
    (brownianSourceVectorModel_measurable d s)).aemeasurable, ?_⟩
  change (Measure.pi (fun _ : Fin d => preBrownianNormalProduct)).map
      (fun ω i => brownianSourceScalarModel t (ω i)-brownianSourceScalarModel s (ω i)) = _
  rw [Measure.pi_map_pi (fun _ : Fin d => hm.aemeasurable)]
  simp only [hl.map_eq, sourceBrownianGaussian]

/-- Gaussian cross-covariance derives independence of the vector increment
from the whole supplied natural past, not just from a fixed finite prefix. -/
theorem brownianSourceVectorModel_increment_indep (d : ℕ) (s t : ℝ≥0) (hst : s < t) :
    Indep (MeasurableSpace.comap (fun ω => brownianSourceVectorModel d t ω-brownianSourceVectorModel d s ω) inferInstance)
      (brownianSourceVectorFiltration d s) (brownianSourceVectorProbability d) := by
  have hG := brownianSourceVectorModel_jointGaussian d
  let X : Fin d → BrownianSourceVectorSample d → ℝ :=
    fun i ω => brownianSourceVectorModel d t ω i-brownianSourceVectorModel d s ω i
  let Y : (Fin d × Iic s) → BrownianSourceVectorSample d → ℝ :=
    fun p ω => brownianSourceVectorModel d p.2 ω p.1
  have hXY : IsGaussianProcess (Sum.elim X Y) (brownianSourceVectorProbability d) := by
    apply hG.of_isGaussianProcess
    rintro (i | p)
    · refine ⟨{(i,t), (i,s)},
        {toFun x := x ⟨(i,t), by simp⟩-x ⟨(i,s), by simp⟩
         map_add' x y := by simp; ring
         map_smul' c x := by simp; ring}, fun ω => rfl⟩
    · refine ⟨{(p.1, (p.2 : ℝ≥0))},
        {toFun x := x ⟨(p.1, (p.2 : ℝ≥0)), by simp⟩
         map_add' x y := by simp
         map_smul' c x := by simp}, fun ω => rfl⟩
  have hX (i : Fin d) : Measurable (X i) :=
    ((measurable_pi_apply i).comp (brownianSourceVectorModel_measurable d t)).sub
      ((measurable_pi_apply i).comp (brownianSourceVectorModel_measurable d s))
  have hY (p : Fin d × Iic s) : Measurable (Y p) :=
    (measurable_pi_apply p.1).comp (brownianSourceVectorModel_measurable d p.2)
  have hcov (i : Fin d) (p : Fin d × Iic s) : covariance (X i) (Y p) (brownianSourceVectorProbability d) = 0 := by
    rw [show X i = (fun ω => brownianSourceVectorModel d t ω i-brownianSourceVectorModel d s ω i) by rfl,
      covariance_fun_sub_left (hG.hasGaussianLaw_eval (i,t)).memLp_two
        (hG.hasGaussianLaw_eval (i,s)).memLp_two (hG.hasGaussianLaw_eval (p.1,p.2)).memLp_two,
      brownianSourceVectorModel_covariance, brownianSourceVectorModel_covariance]
    by_cases hi : i=p.1
    · rw [ite_eq_left hi, ite_eq_left hi, min_eq_right (show (p.2 : ℝ) ≤ t from p.2.2.trans hst.le),
        min_eq_right (show (p.2 : ℝ) ≤ s from p.2.2), sub_self]
    · rw [ite_eq_right hi, ite_eq_right hi, sub_self]
  have hind := hXY.indepFun_of_covariance_eq_zero (fun i => (hX i).aemeasurable)
    (fun p => (hY p).aemeasurable) hcov
  let R : ((Fin d × Iic s) → ℝ) → Iic s → Fin d → ℝ := fun f u i => f (i,u)
  have hR : Measurable R := Measurable.of_eval (fun u => Measurable.of_eval (fun i => measurable_pi_apply _))
  have hh := hind.comp measurable_id hR
  have hI := (IndepFun_iff_Indep _ _ _).mp hh
  simp only [X, Y, R, Function.comp_def, id_eq] at hI
  change Indep _ ((Filtration.natural (brownianSourceVectorModel d) _) s) _
  rw [Filtration.natural_eq_comap]
  convert hI using 1

/-- Actual source Brownian model in every finite dimension, including d>=1. -/
theorem brownian_source_vector_model (d : ℕ) :
    IsSourceFilteredBrownian d (brownianSourceVectorProbability d) (brownianSourceVectorFiltration d)
      (brownianSourceVectorModel d) where
  adapted := brownianSourceVectorModel_adapted d
  continuous_ae := Filter.Eventually.of_forall (brownianSourceVectorModel_continuous d)
  zero_ae := brownianSourceVectorModel_zero_ae d
  increment_law := brownianSourceVectorModel_increment_law d
  increment_indep := brownianSourceVectorModel_increment_indep d

end ProSto.Brownian
