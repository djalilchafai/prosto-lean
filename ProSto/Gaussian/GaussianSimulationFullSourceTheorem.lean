import ProSto.Gaussian.GaussianSimulationSourceLaw
import Mathlib.Probability.IdentDistrib

/-! Complete simulation question exovg.tex:70–72.
Construct a Cholesky factor even for singular PSD covariance; draw d independent
scalar standard normals and return m+Lz. The law is the original N(m,K).
The factor's existence, triangularity, diagonal signs and covariance identity
are derived, never supplied as contracts. -/
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder
noncomputable section
namespace ProSto.Gaussian

def gaussianSimulationCholesky {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := gaussianSimulationGramLower (CFC.sqrt K)

theorem gaussianSimulationCholesky_properties {d : ℕ}
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosSemidef) :
    (∀ i j : Fin d, i < j → gaussianSimulationCholesky K i j = 0) ∧
    (∀ i : Fin d, 0 ≤ gaussianSimulationCholesky K i i) ∧
    gaussianSimulationCholesky K * (gaussianSimulationCholesky K).transpose = K := by
  have hp := gaussianSimulationGramLower_properties (CFC.sqrt K)
  have hA : (CFC.sqrt K).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hAT : (CFC.sqrt K).transpose = CFC.sqrt K := by simpa using hA.isHermitian.eq
  refine ⟨hp.1, hp.2.1, ?_⟩
  change gaussianSimulationGramLower (CFC.sqrt K) *
    (gaussianSimulationGramLower (CFC.sqrt K)).transpose = K
  rw [hp.2.2, hAT, CFC.sqrt_mul_sqrt_self K hK.nonneg]

theorem gaussianSimulation_cholesky_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (Z : Fin d → Ω → ℝ) (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (m : EuclideanSpace ℝ (Fin d)) (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosSemidef) :
    HasLaw (fun ω => gaussianSimulationDraw m (gaussianSimulationCholesky K) (fun i => Z i ω))
      (multivariateGaussian m K) P := by
  have h := gaussianSimulationDraw_hasLaw P Z hind hZ m (gaussianSimulationCholesky K)
  rw [(gaussianSimulationCholesky_properties K hK).2.2] at h
  exact h

/-- A fully constructed finite product of scalar normal sources supplies the algorithm.
It includes d=0; there is no artificial extra scalar input in that case. -/
theorem gaussianSimulation_product_model {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosSemidef) :
    HasLaw (gaussianSimulationDraw m (gaussianSimulationCholesky K))
      (multivariateGaussian m K) (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) := by
  have hind : iIndepFun (fun i (z : Fin d → ℝ) => z i)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have heval (i : Fin d) : HasLaw (fun z : Fin d → ℝ => z i) (gaussianReal 0 1)
      (Measure.pi (fun _ : Fin d => gaussianReal 0 1)) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq⟩
  exact gaussianSimulation_cholesky_hasLaw _ _ hind heval m K hK

/-- Full source simulation: an actual Cholesky factor and coordinate algorithm,
with the law of the original X on its original space. Scalar draws may live on
any other probability space; their joint Gaussian law is not an input. -/
theorem gaussianSimulation_full_source
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') {d : ℕ}
    (m : EuclideanSpace ℝ (Fin d)) (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosSemidef)
    (X : Ω' → EuclideanSpace ℝ (Fin d)) (hX : HasLaw X (multivariateGaussian m K) Q)
    (Z : Fin d → Ω → ℝ) (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    (∀ i j : Fin d, i < j → gaussianSimulationCholesky K i j = 0) ∧
    (∀ i : Fin d, 0 ≤ gaussianSimulationCholesky K i i) ∧
    gaussianSimulationCholesky K * (gaussianSimulationCholesky K).transpose = K ∧
    (∀ (z : Fin d → ℝ) (i : Fin d),
      gaussianSimulationDraw m (gaussianSimulationCholesky K) z i =
        m i + ∑ j, gaussianSimulationCholesky K i j * z j) ∧
    HasLaw (fun ω => gaussianSimulationDraw m (gaussianSimulationCholesky K) (fun i => Z i ω))
      (multivariateGaussian m K) P ∧
    IdentDistrib (fun ω => gaussianSimulationDraw m (gaussianSimulationCholesky K) (fun i => Z i ω))
      X P Q := by
  have hp := gaussianSimulationCholesky_properties K hK
  have h := gaussianSimulation_cholesky_hasLaw P Z hind hZ m K hK
  exact ⟨hp.1, hp.2.1, hp.2.2, fun z i => gaussianSimulationDraw_coordinate m _ z i,
    h, ⟨h.aemeasurable, hX.aemeasurable, h.map_eq.trans hX.map_eq.symm⟩⟩

end ProSto.Gaussian
