import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryClt
import ProSto.Basics.StableLevyOriginalIidModel
import ProSto.Basics.StableDomainOfAttractionGaussianBoundaryNormalizationSeparation

/-! Counterexample to the unqualified non-Gaussian reading of
`ch-brownien.tex:194–197`: an actual centered, non-Gaussian primitive law
with infinite second moment nevertheless has a Gaussian iid sum limit,
with a different logarithmic normalization. The qualified stable-Lévy
claim is not contradicted. Its corrected general asymmetric stable CLT
and process-limit companion remain separate unfinished obligations.
This endpoint proves a scalar original-law counterexample, not a
functional process limit and not completion of the stable-Lévy prose. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomainGaussianBoundaryLaw_not_gaussian (m : ℝ) (v : ℝ≥0) :
    stableDomainGaussianBoundaryLaw ≠ gaussianReal m v := by
  intro he
  apply stableDomainGaussianBoundaryLaw_not_memLp_two
  rw [he]
  exact memLp_id_gaussianReal' 2 (by norm_num)

structure StableDomainGaussianBoundaryCounterexampleData {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ k, Measurable (X k)
  independent : iIndepFun X P
  original_law : ∀ k, HasLaw (X k) stableDomainGaussianBoundaryLaw P
  integrable : ∀ k, Integrable (X k) P
  centered : ∀ k, (∫ ω, X k ω ∂P) = 0
  infinite_second_moment : ∀ k, (∫⁻ ω, ENNReal.ofReal ((X k ω)^2) ∂P) = ⊤
  primitive_not_gaussian : ∀ m : ℝ, ∀ v : ℝ≥0, stableDomainGaussianBoundaryLaw ≠ gaussianReal m v
  positive_scale : ∀ n, 0 < stableDomainGaussianBoundaryScale n
  divergent_scale : Tendsto stableDomainGaussianBoundaryScale atTop atTop
  beyond_square_root_scale : Tendsto (fun n : ℕ => stableDomainGaussianBoundaryScale n/Real.sqrt (n : ℝ)) atTop atTop
  zero_index : ∀ ω, stableDomainGaussianBoundaryRawSum X 0 ω = 0
  gaussian_limit : TendstoInDistribution (stableDomainGaussianBoundaryRawSum X) atTop id
    (fun _ => P) (gaussianReal 0 1)

theorem stableDomain_gaussian_boundary_counterexample_on_original_space
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hl : ∀ k, HasLaw (X k) stableDomainGaussianBoundaryLaw P) :
    StableDomainGaussianBoundaryCounterexampleData P X := by
  refine ⟨hm,hi,hl,(fun k => (hl k).integrable stableDomainGaussianBoundaryLaw_integrable_id),
    (fun k => (hl k).integral_eq.trans stableDomainGaussianBoundaryLaw_mean_zero),?_,
    stableDomainGaussianBoundaryLaw_not_gaussian,stableDomainGaussianBoundaryScale_pos,
    stableDomainGaussianBoundaryScale_tendsto,stableDomainGaussianBoundaryScale_div_sqrt_tendsto,
    stableDomainGaussianBoundaryRawSum_zero X,
    stableDomainGaussianBoundary_original_iid_clt P X hm hi hl⟩
  intro k
  have he := lintegral_map (μ := P) (g := X k) (f := fun x : ℝ => ENNReal.ofReal (x^2))
    (by fun_prop) (hm k)
  rw [(hl k).map_eq] at he
  exact he.symm.trans stableDomainGaussianBoundaryLaw_second_moment_infinite

/-- Concrete satisfiability on the actual product probability space;
no target convergence or variance assumption is supplied. -/
theorem stableDomain_gaussian_boundary_source_counterexample :
    StableDomainGaussianBoundaryCounterexampleData
      (stableLevyOriginalIidLaw stableDomainGaussianBoundaryLaw) stableLevyOriginalCoordinate :=
  stableDomain_gaussian_boundary_counterexample_on_original_space _ _
    stableLevyOriginalCoordinate_measurable (stableLevyOriginalCoordinate_independent _)
    (stableLevyOriginalCoordinate_hasLaw _)

end ProSto.Basics
