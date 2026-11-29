import ProSto.Brownian.SeparableHilbertSequenceEmbedding
import ProSto.Brownian.PreBrownianHilbertFiniteVectors

/-! Actual Gaussian Hilbert series on the explicit countable standard-normal
product probability space. The Hilbert embedding is constructed, and all
Gaussian laws are inherited from the source series/gvec proofs; no target
Gaussian process or Brownian model is assumed. -/
open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H]

def actualHilbertSequenceEmbedding : H →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  Classical.choice (separableHilbert_exists_sequence_embedding H)

def actualHilbertGaussianIsometry : H →ₗᵢ[ℝ] Lp ℝ 2 preBrownianNormalProduct :=
  (preBrownianHilbertIsometry preBrownianNormalProduct
    (fun n (ω : PreBrownianNormalSample) => ω n) preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent).comp (actualHilbertSequenceEmbedding H)

def actualHilbertGaussianVariable (f : H) : PreBrownianNormalSample → ℝ :=
  actualHilbertGaussianIsometry H f

theorem actualHilbertGaussianVariable_measurable (f : H) : Measurable (actualHilbertGaussianVariable H f) :=
  (Lp.stronglyMeasurable _).measurable

theorem actualHilbertGaussianVariable_integral (f : H) :
    preBrownianNormalProduct[actualHilbertGaussianVariable H f] = 0 :=
  preBrownianHilbertVariable_integral preBrownianNormalProduct _ preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent (actualHilbertSequenceEmbedding H f)

theorem actualHilbertGaussianVariable_covariance (f g : H) :
    covariance (actualHilbertGaussianVariable H f) (actualHilbertGaussianVariable H g)
      preBrownianNormalProduct = inner ℝ f g := by
  have hh := preBrownianHilbertVariable_covariance preBrownianNormalProduct _ preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent
    (actualHilbertSequenceEmbedding H f) (actualHilbertSequenceEmbedding H g)
  exact hh.trans ((actualHilbertSequenceEmbedding H).inner_map_map f g)

theorem actualHilbertGaussianVariable_law (f : H) :
    HasLaw (actualHilbertGaussianVariable H f) (gaussianReal 0 (‖f‖₊^2)) preBrownianNormalProduct := by
  have hh := preBrownianHilbertVariable_law preBrownianNormalProduct _ preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent (actualHilbertSequenceEmbedding H f)
  change HasLaw (actualHilbertGaussianVariable H f)
    (gaussianReal 0 (‖actualHilbertSequenceEmbedding H f‖₊^2)) preBrownianNormalProduct at hh
  simpa only [LinearIsometry.nnnorm_map] using hh

theorem actualHilbertGaussianVariable_gaussianProcess {T : Type*} (f : T → H) :
    IsGaussianProcess (fun t => actualHilbertGaussianVariable H (f t)) preBrownianNormalProduct :=
  preBrownianHilbertVariable_isGaussianProcess preBrownianNormalProduct _ preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent
    (fun t => actualHilbertSequenceEmbedding H (f t))

theorem actualHilbertGaussianVariable_add (f g : H) :
    actualHilbertGaussianVariable H (f+g) =ᵐ[preBrownianNormalProduct]
      (fun ω => actualHilbertGaussianVariable H f ω+actualHilbertGaussianVariable H g ω) := by
  change ((actualHilbertGaussianIsometry H (f+g) : Lp ℝ 2 preBrownianNormalProduct) : PreBrownianNormalSample → ℝ) =ᵐ[_] _
  rw [map_add]
  exact Lp.coeFn_add _ _

theorem actualHilbertGaussianVariable_finsetSum {ι : Type*} (s : Finset ι) (f : ι → H) :
    actualHilbertGaussianVariable H (∑ i ∈ s, f i) =ᵐ[preBrownianNormalProduct]
      (fun ω => ∑ i ∈ s, actualHilbertGaussianVariable H (f i) ω) := by
  change ((actualHilbertGaussianIsometry H (∑ i ∈ s, f i) : Lp ℝ 2 preBrownianNormalProduct) : PreBrownianNormalSample → ℝ) =ᵐ[_] _
  rw [map_sum]
  exact Lp.coeFn_fun_finsetSum _ _

end ProSto.Brownian
