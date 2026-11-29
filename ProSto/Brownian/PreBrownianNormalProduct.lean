import ProSto.Brownian.PreBrownianHilbertGaussian
import Mathlib.Probability.Independence.InfinitePi

/-! Concrete nonvacuity for the original premb ingredients: independent
standard normals on their countable product probability space, and an actual
nondegenerate Hilbert Gaussian variable. This is not a continuous Brownian
model and does not claim the later `bm` existence corollary. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

abbrev PreBrownianNormalSample := ℕ → ℝ

def preBrownianNormalProduct : Measure PreBrownianNormalSample :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

instance preBrownianNormalProduct_probability : IsProbabilityMeasure preBrownianNormalProduct := by
  unfold preBrownianNormalProduct
  infer_instance

theorem preBrownianNormalProduct_law (n : ℕ) :
    HasLaw (fun ω : PreBrownianNormalSample => ω n) (gaussianReal 0 1) preBrownianNormalProduct :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) n).hasLaw

theorem preBrownianNormalProduct_independent :
    iIndepFun (fun n (ω : PreBrownianNormalSample) => ω n) preBrownianNormalProduct :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x) (fun _ => measurable_id)

def preBrownianSequenceBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

/-- A concrete variance-one variable constructed by the source's infinite-series map. -/
theorem preBrownian_product_series_nonvacuous :
    HasLaw (preBrownianHilbertVariable preBrownianNormalProduct
      (fun n (ω : PreBrownianNormalSample) => ω n) preBrownianNormalProduct_law
      preBrownianSequenceBasis preBrownianNormalProduct_independent
      (preBrownianSequenceBasis 0)) (gaussianReal 0 1) preBrownianNormalProduct := by
  have hn : ‖preBrownianSequenceBasis 0‖₊ = 1 :=
    Subtype.ext (preBrownianSequenceBasis.orthonormal.1 0)
  simpa only [hn, one_pow] using preBrownianHilbertVariable_law preBrownianNormalProduct
    (fun n (ω : PreBrownianNormalSample) => ω n) preBrownianNormalProduct_law
    preBrownianSequenceBasis preBrownianNormalProduct_independent (preBrownianSequenceBasis 0)

end ProSto.Brownian
