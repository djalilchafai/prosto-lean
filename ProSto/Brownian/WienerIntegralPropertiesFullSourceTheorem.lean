import ProSto.Brownian.WienerIntegralGlobalModification
import ProSto.Brownian.WienerIntegralBasisExpansion
import ProSto.Brownian.WienerIntegralUniformStepLimit

/-! Full source corollary `winint`, ch-brownien.tex 2021–2051. The actual
adapted martingale is distinguished from arbitrary L² representatives; its
continuous modification is constructed from continuous Brownian step paths
using the proved continuous Doob estimate and compact Banach completion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

theorem winint_full_source_theorem :
    (∀ {ι : Type} [Fintype ι] (f : ι → SourceWienerHilbert),
      HasGaussianLaw (fun ω i => sourceWienerVariable P B hB (f i) ω) P ∧
      (∀ i,(∫ ω,sourceWienerVariable P B hB (f i) ω ∂P)=0) ∧
      (∀ i j,covariance (sourceWienerVariable P B hB (f i)) (sourceWienerVariable P B hB (f j)) P = inner ℝ (f i) (f j))) ∧
    (∀ F : Set SourceWienerHilbert,
      iIndepFun (fun f : F => sourceWienerVariable P B hB f) P ↔
        ∀ f g : F,f ≠ g → inner ℝ (f : SourceWienerHilbert) (g : SourceWienerHilbert)=0) ∧
    (∀ f g : SourceWienerHilbert,
      IndepFun (sourceWienerVariable P B hB f) (sourceWienerVariable P B hB g) P ↔
        (∫ x in Ici (0 : ℝ),f x*g x)=0) ∧
    (∀ (t : ℝ≥0) (f : SourceWienerHilbert),
      (∫ ω,B t ω*sourceWienerVariable P B hB f ω ∂P)=∫ x in Ioc (0 : ℝ) t,f x) ∧
    (∀ f : SourceWienerHilbert,∃ M : ℝ≥0 → Ω → ℝ,
      Martingale M (sourceWienerIntegralFiltration B hBm) P ∧
      (∀ t,M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      ∃ Z : ℝ≥0 → Ω → ℝ,(∀ t,Measurable (Z t)) ∧ (∀ ω,Continuous (fun t => Z t ω)) ∧
        (∀ t,Z t =ᵐ[P] M t)) ∧
    (∀ e : HilbertBasis ℕ ℝ SourceWienerHilbert,
      iIndepFun (fun n => sourceWienerVariable P B hB (e n)) P ∧
      (∀ n,HasLaw (sourceWienerVariable P B hB (e n)) (gaussianReal 0 1) P) ∧
      (∀ t : ℝ≥0,HasSum (fun n => (∫ x in Ioc (0 : ℝ) t,(e n) x) • sourceWienerIntegral P B hB (e n))
        (sourceWienerBrownianLp P B hB t))) := by
  refine ⟨?_,?_,?_,sourceWienerVariable_Brownian_product P B hB,?_,?_⟩
  · intro ι _ f
    exact ⟨sourceWienerVariable_finite_gaussian P B hB f,
      fun i => sourceWienerVariable_integral P B hB (f i),
      fun i j => sourceWienerVariable_covariance P B hB (f i) (f j)⟩
  · intro F
    exact sourceWienerVariable_iIndepFun_iff P B hB (fun f : F => f.val)
  · intro f g
    rw [sourceWienerVariable_indepFun_iff P B hB,sourceWienerHilbert_inner_integral]
  · intro f
    obtain ⟨Z,hZm,hZc,hZe⟩ := sourceWiener_continuous_modification_exists P B hB hBm f
    refine ⟨sourceWienerMartingale P B hB hBm f,sourceWienerMartingale_isMartingale P B hB hBm f,
      sourceWienerMartingale_ae P B hB hBm f,Z,hZm,hZc,?_⟩
    intro t
    exact (hZe t).trans (sourceWienerMartingale_ae P B hB hBm f t).symm
  · intro e
    exact ⟨(sourceWienerBasis_iid P B hB e).1,(sourceWienerBasis_iid P B hB e).2,
      sourceWienerBasis_Brownian_hasSum P B hB e⟩

end ProSto.Brownian
