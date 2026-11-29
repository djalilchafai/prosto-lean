import ProSto.Brownian.BrownianSourceScalarHolder
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Source `bm`: independent coordinates give actual finite-dimensional models
from the already constructed scalar Brownian process. Joint Gaussianity and
coordinate covariance are derived on the finite product probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev BrownianSourceVectorSample (d : ℕ) := Fin d → PreBrownianNormalSample

def brownianSourceVectorProbability (d : ℕ) : Measure (BrownianSourceVectorSample d) :=
  Measure.pi (fun _ : Fin d => preBrownianNormalProduct)

instance brownianSourceVectorProbability_isProbability (d : ℕ) :
    IsProbabilityMeasure (brownianSourceVectorProbability d) := by
  unfold brownianSourceVectorProbability
  infer_instance

theorem brownianSourceVector_eval_map (d : ℕ) (i : Fin d) :
    (brownianSourceVectorProbability d).map (Function.eval i) = preBrownianNormalProduct :=
  (measurePreserving_eval (fun _ : Fin d => preBrownianNormalProduct) i).map_eq

def brownianSourceVectorModel (d : ℕ) (t : ℝ≥0) (ω : BrownianSourceVectorSample d) : Fin d → ℝ :=
  fun i => brownianSourceScalarModel t (ω i)

theorem brownianSourceVectorModel_measurable (d : ℕ) (t : ℝ≥0) :
    Measurable (brownianSourceVectorModel d t) :=
  Measurable.of_eval (fun i => (brownianSourceScalarModel_measurable t).comp (measurable_pi_apply i))

theorem brownianSourceVectorModel_continuous (d : ℕ) (ω : BrownianSourceVectorSample d) :
    Continuous (fun t => brownianSourceVectorModel d t ω) :=
  continuous_pi (fun i => brownianSourceScalarModel_modification.continuous (ω i))

theorem brownianSourceVectorModel_jointGaussian (d : ℕ) :
    IsGaussianProcess (fun p : Fin d × ℝ≥0 => fun ω => brownianSourceVectorModel d p.2 ω p.1)
      (brownianSourceVectorProbability d) := by
  classical
  constructor
  intro I
  let S : Finset ℝ≥0 := I.image Prod.snd
  let Z : PreBrownianNormalSample → S → ℝ := fun ω s => brownianSourceScalarModel s ω
  have hZm : Measurable Z := Measurable.of_eval (fun s => brownianSourceScalarModel_measurable s)
  have hZG : HasGaussianLaw Z preBrownianNormalProduct :=
    brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw S
  have hInd : iIndepFun (fun (i : Fin d) (ω : BrownianSourceVectorSample d) => Z (ω i))
      (brownianSourceVectorProbability d) := by
    exact iIndepFun_pi (fun _ => hZm.aemeasurable)
  have hGProd (i : Fin d) : HasGaussianLaw (fun ω : BrownianSourceVectorSample d => Z (ω i))
      (brownianSourceVectorProbability d) := by
    refine ⟨(hZm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    have he : (brownianSourceVectorProbability d).map (fun ω => Z (ω i)) = preBrownianNormalProduct.map Z := by
      calc
        (brownianSourceVectorProbability d).map (fun ω => Z (ω i)) =
            ((brownianSourceVectorProbability d).map (Function.eval i)).map Z :=
          (Measure.map_map hZm (show Measurable (Function.eval i : BrownianSourceVectorSample d → PreBrownianNormalSample) from measurable_pi_apply i)).symm
        _ = _ := by rw [brownianSourceVector_eval_map]
    rw [he]
    exact hZG.isGaussian_map
  have hJoint := hInd.hasGaussianLaw hGProd
  let L : (Fin d → S → ℝ) →L[ℝ] (I → ℝ) :=
    {toFun v p := v p.1.1 ⟨p.1.2, Finset.mem_image.mpr ⟨p.1, p.2, rfl⟩⟩
     map_add' v w := by ext; simp
     map_smul' c v := by ext; simp}
  have hh := hJoint.map_fun L
  exact hh

theorem brownianSourceVectorModel_covariance (d : ℕ) (i j : Fin d) (s t : ℝ≥0) :
    covariance (fun ω => brownianSourceVectorModel d s ω i)
      (fun ω => brownianSourceVectorModel d t ω j) (brownianSourceVectorProbability d) =
      if i=j then min (s : ℝ) t else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    have hh : covariance (brownianSourceScalarModel s) (brownianSourceScalarModel t)
        ((brownianSourceVectorProbability d).map (Function.eval i)) =
      covariance (fun ω => brownianSourceScalarModel s (ω i))
        (fun ω => brownianSourceScalarModel t (ω i)) (brownianSourceVectorProbability d) :=
      covariance_map (brownianSourceScalarModel_measurable s).aestronglyMeasurable
        (brownianSourceScalarModel_measurable t).aestronglyMeasurable (measurable_pi_apply i).aemeasurable
    rw [brownianSourceVector_eval_map] at hh
    exact hh.symm.trans (brownianSourceScalarModel_isBrownian.toIsPreBrownianReal.covariance_eval s t)
  · rw [ite_eq_right hij]
    have hInd : iIndepFun (fun (i : Fin d) (ω : BrownianSourceVectorSample d) => ω i)
        (brownianSourceVectorProbability d) := iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hh := (hInd.indepFun hij).comp (brownianSourceScalarModel_measurable s)
      (brownianSourceScalarModel_measurable t)
    exact hh.covariance_eq_zero
      ((brownianSourceVectorModel_jointGaussian d).hasGaussianLaw_eval (i,s)).memLp_two
      ((brownianSourceVectorModel_jointGaussian d).hasGaussianLaw_eval (j,t)).memLp_two

end ProSto.Brownian
