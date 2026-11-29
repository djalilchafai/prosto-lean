import ProSto.Gaussian.GaussianIsotropicFullSourceTheorem
import ProSto.Gaussian.SourcePSDCovarianceRealization
import ProSto.Brownian.SourceGaussianWienerPathLaw
import ProSto.Brownian.WienerIntegralStepPaths

/-! Census exhaustiveness batch `cx-gaussiennes-b` (source `ch-gaussiennes.tex`, v2).

* lines 20–23: the law on the space of continuous paths of an *arbitrary*
  standard real Brownian motion (paths a.s. continuous, as in Definition bm) is a
  Gaussian measure
  (the accepted endpoint `donskerWienerMeasure_isGaussian` concerns the constructed
  Wiener measure; here the original process and probability space are kept);
* line 47: definition of an isotropic square-integrable random vector
  (`m = 0` and `K = σ² Iₙ`, `σ ≥ 0`), with its Gaussian characterization;
* lines 108–111: a symmetric matrix with nonnegative spectrum (hypothesis taken
  literally, through Mathlib's `spectrum ℝ K`) is the covariance matrix of a
  Gaussian random vector, and simulation of `𝒩(m,K)` as `m + A Z` for any
  factor `K = A Aᵀ`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

noncomputable section

namespace ProSto.Gaussian

/-! ### Isotropy (line 47) -/

/-- `ch-gaussiennes.tex` line 47: a random vector `X` of `ℝⁿ` with square-integrable
components is *isotrope* when its mean is `0` and its covariance matrix is `σ² Iₙ`
for some `σ ≥ 0`. Mean and covariance are those of the original random vector. -/
def CensusIsIsotropicVector {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, MemLp (fun ω => X ω i) 2 P) ∧ (∫ ω, X ω ∂P) = 0 ∧
    ∃ σ : ℝ, 0 ≤ σ ∧ ∀ i j,
      covariance (fun ω => X ω i) (fun ω => X ω j) P = (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) i j

/-- For a Gaussian vector `X ∼ 𝒩(m,K)`, the line-47 isotropy is exactly
`m = 0 ∧ K = σ² I` (the parameters used by the accepted isotropic endpoints), and it is
equivalent to invariance of the law under every orthogonal transformation. -/
theorem census_isIsotropic_gaussian_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n))
    (m : EuclideanSpace ℝ (Fin n)) (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (hLaw : HasLaw X (multivariateGaussian m K) P) :
    (CensusIsIsotropicVector P X ↔ m = 0 ∧ ∃ σ : ℝ, 0 ≤ σ ∧ K = σ ^ 2 • 1) ∧
    (CensusIsIsotropicVector P X ↔
      ∀ U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        P.map (fun ω => U (X ω)) = P.map X) := by
  have hmem : ∀ i, MemLp (fun ω => X ω i) 2 P := by
    intro i
    have hG : MemLp (fun x : EuclideanSpace ℝ (Fin n) => x i) 2 (multivariateGaussian m K) := by
      have := IsGaussian.memLp_two_id (μ := multivariateGaussian m K)
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' this
    rw [← hLaw.map_eq] at hG
    exact (memLp_map_measure_iff (by fun_prop) hLaw.aemeasurable).mp hG
  have hmean : (∫ ω, X ω ∂P) = m := by
    calc (∫ ω, X ω ∂P) = ∫ x, x ∂(P.map X) :=
          (integral_map hLaw.aemeasurable aestronglyMeasurable_id).symm
      _ = m := by rw [hLaw.map_eq, integral_id_multivariateGaussian]
  have hcov := canonicalGaussian_coordinate_covariance X m K hK hLaw
  have h1 : CensusIsIsotropicVector P X ↔ m = 0 ∧ ∃ σ : ℝ, 0 ≤ σ ∧ K = σ ^ 2 • 1 := by
    unfold CensusIsIsotropicVector
    simp only [hmean, hcov]
    constructor
    · rintro ⟨-, hm, σ, hσ, hK'⟩
      exact ⟨hm, σ, hσ, Matrix.ext hK'⟩
    · rintro ⟨hm, σ, hσ, rfl⟩
      exact ⟨hmem, hm, σ, hσ, fun _ _ => rfl⟩
  refine ⟨h1, h1.trans ?_⟩
  exact ((gaussianIsotropic_full_source P X m K hK hLaw).2.2.1).symm

/-! ### Covariance realization and simulation (lines 108–111) -/

/-- For a real square matrix, "symmetric with spectrum `≥ 0`" is equivalent to
positive semidefiniteness (so the hypothesis of the endpoints below is not stronger). -/
theorem census_symm_nonneg_spectrum_iff_posSemidef {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    (K.transpose = K ∧ ∀ x ∈ spectrum ℝ K, 0 ≤ x) ↔ K.PosSemidef := by
  constructor
  · rintro ⟨hs, hsp⟩
    have hH : K.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    exact hH.posSemidef_iff_eigenvalues_nonneg.mpr
      (fun i => hsp _ (hH.eigenvalues_mem_spectrum_real i))
  · intro hK
    refine ⟨by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq, ?_⟩
    intro x hx
    rw [hK.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hK.eigenvalues_nonneg i

/-- Lines 108–109: every symmetric matrix with nonnegative spectrum is the covariance
matrix of a Gaussian random vector, here `m + A Z` on the standard product space with
`A` the Cholesky factor (lower triangular, `A Aᵀ = K`), for any prescribed mean `m`. -/
theorem census_symm_nonneg_spectrum_gaussian_covariance {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hs : K.transpose = K) (hsp : ∀ x ∈ spectrum ℝ K, 0 ≤ x)
    (m : EuclideanSpace ℝ (Fin n)) :
    let P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let X := gaussianSimulationDraw m (gaussianSimulationCholesky K)
    HasLaw X (multivariateGaussian m K) P ∧ (∫ z, X z ∂P) = m ∧
      ∀ i j, covariance (fun z => X z i) (fun z => X z j) P = K i j := by
  intro P X
  have hK := (census_symm_nonneg_spectrum_iff_posSemidef K).mp ⟨hs, hsp⟩
  have hX : HasLaw X (multivariateGaussian m K) P := gaussianSimulation_product_model m K hK
  refine ⟨hX, ?_, canonicalGaussian_coordinate_covariance X m K hK hX⟩
  calc (∫ z, X z ∂P) = ∫ x, x ∂(P.map X) :=
        (integral_map hX.aemeasurable aestronglyMeasurable_id).symm
    _ = m := by rw [hX.map_eq, integral_id_multivariateGaussian]

/-- Lines 110–111: simulation of `𝒩(m,K)` by reduction to `𝒩(0,1)`: for any factor
`K = A Aᵀ` (spectral or Cholesky, both provided by `source_psd_covariance_realization`)
and i.i.d. `𝒩(0,1)` scalars `Z₁,…,Zₙ` on any probability space, `m + A Z ∼ 𝒩(m,K)`. -/
theorem census_gaussian_simulation_any_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hind : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (m : EuclideanSpace ℝ (Fin n)) (K A : Matrix (Fin n) (Fin n) ℝ) (hA : A * A.transpose = K) :
    HasLaw (fun ω => gaussianSimulationDraw m A (fun i => Z i ω)) (multivariateGaussian m K) P ∧
      ∀ ω i, gaussianSimulationDraw m A (fun i => Z i ω) i = m i + ∑ j, A i j * Z j ω := by
  refine ⟨hA ▸ gaussianSimulationDraw_hasLaw P Z hind hZ m A, fun ω i => ?_⟩
  exact gaussianSimulationDraw_coordinate m A _ i

end ProSto.Gaussian

namespace ProSto.Brownian

/-! ### Brownian motion as an infinite-dimensional Gaussian vector (lines 20–23) -/

/-- Auxiliary everywhere-continuous variant (the source endpoint is
`census_brownian_path_law_isGaussian_ae`): for a standard real Brownian motion `B`
whose paths are all continuous, its law on the space `C(ℝ≥0, ℝ)` of continuous functions is a
Brownian (Wiener) law whose coordinate process is Gaussian, and it is a Gaussian
measure on that infinite-dimensional space. -/
theorem census_brownian_path_law_isGaussian
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous (fun t => B t ω)) :
    let path : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => B t ω, hc ω⟩
    Measurable path ∧ IsProbabilityMeasure (P.map path) ∧
      IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map path) ∧
      IsGaussianProcess (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map path) ∧
      IsGaussian (P.map path) ∧ ¬ FiniteDimensional ℝ C(ℝ≥0, ℝ) := by
  intro path
  have hpath : Measurable path := ContinuousMap.measurable_iff_eval.mpr hm
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hQ : IsProbabilityMeasure (P.map path) :=
    (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).mpr hP
  have hBr : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map path) := by
    refine ⟨⟨?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
    intro I
    have hI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      measurable_pi_iff.mpr (fun i => ContinuousMap.measurable_eval i.val)
    refine ⟨hI.aemeasurable, ?_⟩
    rw [Measure.map_map hI hpath]
    exact (hB.hasLaw I).map_eq
  exact ⟨hpath, hQ, hBr, hBr.isGaussianProcess,
    gaussian_path_law_of_gaussian_process _ hBr.isGaussianProcess,
    real_path_space_not_finiteDimensional⟩

/-- Lines 20–23, with the hypothesis of the course's Definition bm (ch-brownien.tex
l.118–139) and of Mathlib's `IsBrownianReal`: trajectories only *almost surely*
continuous. For an arbitrary standard real Brownian motion `B` with measurable
coordinates, there is a measurable path map `X : Ω → C(ℝ≥0, ℝ)` equal to `B` at all
times almost surely (accepted `sourceWiener_continuous_Brownian_representative`); its
law on the space of continuous functions is Brownian (Wiener law), its coordinate
process is Gaussian, and it is a Gaussian measure on that infinite-dimensional space. -/
theorem census_brownian_path_law_isGaussian_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∃ X : Ω → C(ℝ≥0, ℝ), Measurable X ∧ (∀ᵐ ω ∂P, ∀ t, X ω t = B t ω) ∧
      IsProbabilityMeasure (P.map X) ∧
      IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map X) ∧
      IsGaussianProcess (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map X) ∧
      IsGaussian (P.map X) ∧ ¬ FiniteDimensional ℝ C(ℝ≥0, ℝ) := by
  obtain ⟨X, hX, hae⟩ := sourceWiener_continuous_Brownian_representative P B hB hm
  have hBr : IsBrownianReal (fun t (w : C(ℝ≥0, ℝ)) => w t) (P.map X) := by
    refine ⟨⟨?_⟩, Filter.Eventually.of_forall fun w => w.continuous⟩
    intro I
    have hI : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun t => w t)) :=
      measurable_pi_iff.mpr (fun i => ContinuousMap.measurable_eval i.val)
    refine ⟨hI.aemeasurable, ?_⟩
    rw [Measure.map_map hI hX, ← (hB.hasLaw I).map_eq]
    apply Measure.map_congr
    filter_upwards [hae] with ω hω
    funext i
    simp [Function.comp, hω]
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hQ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr hP
  exact ⟨X, hX, hae, hQ, hBr, hBr.isGaussianProcess,
    gaussian_path_law_of_gaussian_process _ hBr.isGaussianProcess,
    real_path_space_not_finiteDimensional⟩

end ProSto.Brownian
