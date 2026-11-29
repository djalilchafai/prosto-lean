import ProSto.Brownian.BrownianIntervalHilbert
import ProSto.Brownian.KolmogorovUnitModification
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Source [0,1]-to-half-line remark: the actual interval series produce
independent identically distributed unit pre-Brownian blocks. Independence
and their laws are derived; neither is assumed as a process-level contract. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

theorem brownianActualUnitBlock_measurable (n : ℕ) (u : unitInterval) :
    Measurable (brownianActualUnitBlock n u) := actualHilbertGaussianVariable_measurable _ _

theorem brownianActualUnitBlock_integral (n : ℕ) (u : unitInterval) :
    preBrownianNormalProduct[brownianActualUnitBlock n u] = 0 := actualHilbertGaussianVariable_integral _ _

theorem brownianActualUnitBlock_covariance (n : ℕ) (u v : unitInterval) :
    covariance (brownianActualUnitBlock n u) (brownianActualUnitBlock n v) preBrownianNormalProduct = min (u : ℝ) v :=
  (actualHilbertGaussianVariable_covariance _ _ _).trans (brownianUnitBlockVector_inner n u v)

theorem brownianActualUnitBlocks_independent :
    iIndepFun (fun n ω (u : unitInterval) => brownianActualUnitBlock n u ω) preBrownianNormalProduct := by
  have hg := actualHilbertGaussianVariable_gaussianProcess ActualBrownianHilbert
    (fun p : (n : ℕ) × unitInterval => brownianUnitBlockVector p.1 p.2)
  apply hg.iIndepFun_of_covariance_eq_zero
    (fun n u => (brownianActualUnitBlock_measurable n u).aemeasurable)
  intro n m hnm u v
  exact (actualHilbertGaussianVariable_covariance _ _ _).trans
    (brownianUnitBlockVector_orthogonal n m hnm u v)

theorem brownianAuxiliaryIndicatorProcess_measurable (t : ℝ≥0) :
    Measurable (brownianAuxiliaryIndicatorProcess t) := actualHilbertGaussianVariable_measurable _ _

theorem brownianAuxiliaryIndicatorProcess_preBrownian :
    IsPreBrownianReal brownianAuxiliaryIndicatorProcess preBrownianNormalProduct := by
  apply IsGaussianProcess.isPreBrownianReal_of_covariance
    (actualHilbertGaussianVariable_gaussianProcess ActualBrownianHilbert brownianTimeVector)
    (fun t => actualHilbertGaussianVariable_integral _ _)
  intro s t hst
  have hh := (actualHilbertGaussianVariable_covariance ActualBrownianHilbert
    (brownianTimeVector s) (brownianTimeVector t)).trans (brownianTimeVector_inner s t)
  exact hh.trans (min_eq_left (show (s : ℝ) ≤ t from hst))

def brownianActualIncrementBlock (a t : ℝ≥0) : PreBrownianNormalSample → ℝ :=
  actualHilbertGaussianVariable ActualBrownianHilbert (brownianIntervalVector a ((a : ℝ)+(t : ℝ)))

theorem brownianActualIncrementBlock_eq_shift (a t : ℝ≥0) :
    brownianActualIncrementBlock a t =ᵐ[preBrownianNormalProduct]
      (fun ω => brownianAuxiliaryIndicatorProcess (a+t) ω-brownianAuxiliaryIndicatorProcess a ω) := by
  have hv : brownianTimeVector (a+t) =
      brownianTimeVector a+brownianIntervalVector a ((a : ℝ)+(t : ℝ)) := by
    exact (brownianIntervalVector_add (NNReal.coe_nonneg a)
      (le_add_of_nonneg_right (NNReal.coe_nonneg t))).symm
  have hh := actualHilbertGaussianVariable_add ActualBrownianHilbert (brownianTimeVector a)
    (brownianIntervalVector a ((a : ℝ)+(t : ℝ)))
  rw [← hv] at hh
  filter_upwards [hh] with ω hω
  change brownianAuxiliaryIndicatorProcess (a+t) ω =
    brownianAuxiliaryIndicatorProcess a ω+brownianActualIncrementBlock a t ω at hω
  linarith

theorem brownianActualIncrementBlock_preBrownian (a : ℝ≥0) :
    IsPreBrownianReal (brownianActualIncrementBlock a) preBrownianNormalProduct :=
  (brownianAuxiliaryIndicatorProcess_preBrownian.shift a).congr
    (fun t => (brownianActualIncrementBlock_eq_shift a t).symm)

theorem brownian_preBrownian_path_law_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : ℝ≥0 → Ω → ℝ) (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (hBm : ∀ t, Measurable (B t)) (hCm : ∀ t, Measurable (C t)) :
    P.map (fun ω t => B t ω) = P.map (fun ω t => C t ω) := by
  apply (map_eq_iff_forall_finset_map_restrict_eq
    (Measurable.of_eval hBm).aemeasurable (Measurable.of_eval hCm).aemeasurable).mpr
  intro I
  exact (hB.hasLaw I).map_eq.trans (hC.hasLaw I).map_eq.symm

theorem brownianActualUnitBlock_eq_increment (n : ℕ) (u : unitInterval) :
    brownianActualUnitBlock n u = brownianActualIncrementBlock n (kolconUnitTime u) := by
  simp only [brownianActualUnitBlock, brownianActualIncrementBlock, brownianUnitBlockVector,
    kolconUnitTime, NNReal.coe_natCast]
  rfl

theorem brownianActualUnitBlock_zero_aux (u : unitInterval) :
    brownianActualUnitBlock 0 u = brownianAuxiliaryIndicatorProcess (kolconUnitTime u) := by
  simp only [brownianActualUnitBlock, brownianAuxiliaryIndicatorProcess,
    brownianUnitBlockVector, brownianTimeVector, kolconUnitTime, Nat.cast_zero, zero_add]
  rfl

/-- Entire unit-path laws agree, including the uncountable time index. -/
theorem brownianActualUnitBlocks_identical_path_law (n : ℕ) :
    preBrownianNormalProduct.map (fun ω (u : unitInterval) => brownianActualUnitBlock n u ω) =
      preBrownianNormalProduct.map (fun ω (u : unitInterval) => brownianActualUnitBlock 0 u ω) := by
  have hB : Measurable (fun ω t => brownianActualIncrementBlock n t ω) :=
    Measurable.of_eval (fun t => actualHilbertGaussianVariable_measurable _ _)
  have hC : Measurable (fun ω t => brownianAuxiliaryIndicatorProcess t ω) :=
    Measurable.of_eval brownianAuxiliaryIndicatorProcess_measurable
  have hh := brownian_preBrownian_path_law_eq preBrownianNormalProduct
    (brownianActualIncrementBlock n) brownianAuxiliaryIndicatorProcess
    (brownianActualIncrementBlock_preBrownian n) brownianAuxiliaryIndicatorProcess_preBrownian
    (fun t => actualHilbertGaussianVariable_measurable _ _) brownianAuxiliaryIndicatorProcess_measurable
  let R : (ℝ≥0 → ℝ) → unitInterval → ℝ := fun f u => f (kolconUnitTime u)
  have hR : Measurable R := Measurable.of_eval (fun u => measurable_pi_apply _)
  have hp := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ.map R) hh
  rw [Measure.map_map hR hB, Measure.map_map hR hC] at hp
  change preBrownianNormalProduct.map (fun ω u => brownianActualIncrementBlock n (kolconUnitTime u) ω) =
    preBrownianNormalProduct.map (fun ω u => brownianAuxiliaryIndicatorProcess (kolconUnitTime u) ω) at hp
  simpa only [← brownianActualUnitBlock_eq_increment, ← brownianActualUnitBlock_zero_aux] using hp

end ProSto.Brownian
