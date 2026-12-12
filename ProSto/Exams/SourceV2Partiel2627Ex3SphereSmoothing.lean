import ProSto.Exams.SourceV2Partiel2627Ex3SphereInvariance
import ProSto.Gaussian.MaxwellSmoothingConvolutionKernel
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Partiel 2026–2027, exercise « Loi uniforme sur la sphère », question 4

Source: `partiel-prosto-2026-2027.tex`, statement l. 166–177, solution l. 508–536.
Alternative proof of `X ∼ σ_{n-1}` by Gaussian smoothing `Y_ε = X + ε Z`:
(a) conditional law and radial density of `Y_ε`; (b) uniform direction independent of the
norm, by polar coordinates; (c) limit `ε → 0`. The proof of (c) does not use the Fourier
argument of question 3.
-/

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

noncomputable section

namespace ProSto.Exams.Partiel2627Sphere

/-- `Y_ε = X + ε Z` (l. 166–168). -/
def Yeps {Ω : Type*} {n : ℕ} (X Z : Ω → Rn n) (ε : ℝ) (ω : Ω) : Rn n := X ω + ε • Z ω

/-- The density `p_ε(y) = (2πε²)^{-n/2} 𝔼 exp(-‖y - X‖²/(2ε²))` (l. 512–514). -/
def pEps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Ω → Rn n) (ε : ℝ)
    (y : Rn n) : ℝ :=
  (2 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * ∫ ω, Real.exp (-‖y - X ω‖ ^ 2 / (2 * ε ^ 2)) ∂P

theorem gaussian_shift_law {n : ℕ} (x : Rn n) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian (Rn n)).map (fun z => x + ε • z) =
      multivariateGaussian x (ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [← ProSto.Gaussian.multivariateGaussian_isotropic_standardize x ε hε,
    Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← Measure.map_id (μ := multivariateGaussian x _)]
  congr 1
  funext z
  simp [smul_smul, mul_inv_cancel₀ hε.ne']

theorem measurable_Yeps_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X Z : Ω → Rn n} (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (ε : ℝ) :
    AEMeasurable (Yeps X Z ε) P := by
  unfold Yeps; exact hX.add (hZ.const_smul ε)

/-- The Gaussian kernel `k_ε(u) = (2πε²)^{-n/2} exp(-‖u‖²/(2ε²))` is bounded, so integrable
against any probability. -/
theorem integrable_exp_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Rn n} (hX : AEMeasurable X P) (ε : ℝ) (y : Rn n) :
    Integrable (fun ω => Real.exp (-‖y - X ω‖ ^ 2 / (2 * ε ^ 2))) P := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem pEps_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Ω → Rn n)
    (ε : ℝ) (y : Rn n) : 0 ≤ pEps P X ε y := by
  unfold pEps
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun ω => (Real.exp_pos _).le)

/-- **Q4a, solution l. 509–515.** `Y_ε = X + εZ` with `Z ∼ N(0, I_n)` independent of `X`, `ε > 0`:
conditionally on `X = x`, `Y_ε ∼ N(x, ε² I_n)`, and `Y_ε` has the density `p_ε`. -/
theorem Yeps_condDistrib_and_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X Z : Ω → Rn n) (hX : AEMeasurable X P)
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P)
    (hXZ : IndepFun X Z P) {ε : ℝ} (hε : 0 < ε) :
    (∀ᵐ x ∂(P.map X), condDistrib (Yeps X Z ε) X P x =
      multivariateGaussian x (ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) ∧
    P.map (Yeps X Z ε) = volume.withDensity (fun y => ENNReal.ofReal (pEps P X ε y)) := by
  have hZm := hZ.aemeasurable
  have hZlaw : P.map Z = stdGaussian (Rn n) := by rw [hZ.map_eq, multivariateGaussian_zero_one]
  have hYm := measurable_Yeps_ae hX hZm ε
  constructor
  · -- the kernel `x ↦ N(x, ε² I_n)`
    let κ : Kernel (Rn n) (Rn n) :=
      ⟨fun x => multivariateGaussian x (ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)),
        (measurable_multivariateGaussian (ι := Fin n)).comp
          (f := fun x : Rn n => (x, ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)))
          (measurable_id.prodMk measurable_const)⟩
    have : IsMarkovKernel κ := ⟨fun x => by
      change IsProbabilityMeasure (multivariateGaussian x _); infer_instance⟩
    have hjoint : P.map (fun ω => (X ω, Yeps X Z ε ω)) = P.map X ⊗ₘ κ := by
      have hT : Measurable (fun p : Rn n × Rn n => (p.1, p.1 + ε • p.2)) := by fun_prop
      have hXZm : AEMeasurable (fun ω => (X ω, Z ω)) P := hX.prodMk hZm
      have h1 : P.map (fun ω => (X ω, Yeps X Z ε ω)) =
          (P.map (fun ω => (X ω, Z ω))).map (fun p : Rn n × Rn n => (p.1, p.1 + ε • p.2)) := by
        rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hXZm]; rfl
      rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hX hZm).1 hXZ, hZlaw]
      ext s hs
      rw [Measure.map_apply hT hs, Measure.prod_apply (hT hs), Measure.compProd_apply hs]
      apply lintegral_congr
      intro x
      change stdGaussian (Rn n) _ = multivariateGaussian x _ _
      rw [← gaussian_shift_law x hε, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
      rfl
    have := condDistrib_ae_eq_of_measure_eq_compProd hX hYm hjoint
    filter_upwards [this] with x hx
    rw [hx]; rfl
  · have hW : P.map (fun ω => ε • Z ω) =
        multivariateGaussian 0 (ε ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      change P.map ((fun z : Rn n => ε • z) ∘ Z) = _
      rw [← AEMeasurable.map_map_of_aemeasurable (f := Z) (g := fun z : Rn n => ε • z)
        (by fun_prop) hZm, hZlaw, ← gaussian_shift_law 0 hε]
      simp
    have hconv : P.map (Yeps X Z ε) = (P.map X).conv (P.map (fun ω => ε • Z ω)) :=
      (hXZ.comp measurable_id (measurable_const_smul ε)).map_add_eq_map_conv_map₀ hX
        (hZm.const_smul ε)
    rw [hconv, hW, ProSto.Gaussian.gaussianIsotropic_density n ε hε,
      ProSto.Gaussian.finiteMeasure_conv_withDensity_eq_kernel (P.map X) _ (by
        unfold ProSto.Gaussian.gaussianIsotropicDensity; fun_prop)]
    congr 1
    funext y
    rw [lintegral_map' (by unfold ProSto.Gaussian.gaussianIsotropicDensity; fun_prop) hX,
      ← ofReal_integral_eq_lintegral_ofReal]
    · congr 1
      rw [pEps, ← integral_const_mul]
      congr 1; funext ω
      rw [gaussianIsotropicDensity_eq hε]
    · simp_rw [gaussianIsotropicDensity_eq hε]
      exact (integrable_exp_shift P hX ε y).const_mul _
    · exact Filter.Eventually.of_forall fun ω => by
        unfold ProSto.Gaussian.gaussianIsotropicDensity; positivity

/-- Invariance of `p_ε` (l. 517–519): `‖Oy - X‖ = ‖y - OᵀX‖` and `OᵀX` has the law of `X`. -/
theorem pEps_act {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (X : Ω → Rn n)
    (hX : AEMeasurable X P)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X) (ε : ℝ)
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) (y : Rn n) :
    pEps P X ε (act O y) = pEps P X ε y := by
  have hOt := transpose_mem_orthMat hO
  let g : Rn n → ℝ := fun x => Real.exp (-‖y - x‖ ^ 2 / (2 * ε ^ 2))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have key : ∫ ω, g (act O.transpose (X ω)) ∂P = ∫ ω, g (X ω) ∂P := by
    rw [← integral_map (μ := P) (φ := fun ω => act O.transpose (X ω))
      ((measurable_act _).comp_aemeasurable hX) hg.aestronglyMeasurable,
      hinv _ hOt, integral_map hX hg.aestronglyMeasurable]
  unfold pEps
  refine congrArg (fun t => (2 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * t) ?_
  refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans key
  have hn : ‖act O y - X ω‖ = ‖y - act O.transpose (X ω)‖ := by
    rw [← norm_act hOt, show act O.transpose (act O y - X ω) =
        act O.transpose (act O y) - act O.transpose (X ω) from
          (Matrix.toEuclideanLin O.transpose).map_sub _ _, ← act_mul,
      show O.transpose * O = 1 from hO, act_one]
  change Real.exp (-‖act O y - X ω‖ ^ 2 / (2 * ε ^ 2)) =
    Real.exp (-‖y - act O.transpose (X ω)‖ ^ 2 / (2 * ε ^ 2))
  rw [hn]

theorem continuous_pEps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} {X : Ω → Rn n} (hX : AEMeasurable X P) (ε : ℝ) : Continuous (pEps P X ε) := by
  unfold pEps
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => 1)
    (fun y => by fun_prop) (fun y => Filter.Eventually.of_forall fun ω => ?_)
    (integrable_const 1) (Filter.Eventually.of_forall fun ω => by fun_prop))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- The radial profile `g_ε(r) = p_ε(r e₁)`. -/
def gEps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} [NeZero n] (X : Ω → Rn n)
    (ε : ℝ) (r : ℝ) : ℝ := pEps P X ε (r • e₁ n)

theorem pEps_radial {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} [NeZero n]
    (X : Ω → Rn n) (hX : AEMeasurable X P)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X) (ε : ℝ) (y : Rn n) :
    pEps P X ε y = gEps P X ε ‖y‖ := by
  unfold gEps
  by_cases hy : y = 0
  · rw [hy, norm_zero, zero_smul]
  obtain ⟨O, hO, hOy⟩ := orthMat_transitive (norm_dir_of_ne_zero hy) (e₁_mem n)
  rw [← pEps_act P X hX hinv ε hO y, ← smul_dir_self hy, act_smul, hOy, smul_dir_self hy]

/-- **Q4a, l. 170–172 (solution l. 509–519).** Under the invariance of `X`, `Y_ε` has the
density `p_ε`, with `p_ε(Oy) = p_ε(y)` for `O ∈ 𝕆_n` and `p_ε(y) = g_ε(‖y‖)` (`g_ε` continuous):
the density depends only on the norm of its argument. -/
theorem Yeps_radial_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (X Z : Ω → Rn n) (hX : AEMeasurable X P)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X)
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P)
    (hXZ : IndepFun X Z P) {ε : ℝ} (hε : 0 < ε) :
    P.map (Yeps X Z ε) = volume.withDensity (fun y => ENNReal.ofReal (pEps P X ε y)) ∧
    (∀ O ∈ orthMat n, ∀ y, pEps P X ε (act O y) = pEps P X ε y) ∧
    Continuous (gEps P X ε) ∧ (∀ y, pEps P X ε y = gEps P X ε ‖y‖) ∧
    P.map (Yeps X Z ε) = volume.withDensity (fun y => ENNReal.ofReal (gEps P X ε ‖y‖)) := by
  have h1 := (Yeps_condDistrib_and_density P X Z hX hZ hXZ hε).2
  have hrad := pEps_radial P X hX hinv ε
  refine ⟨h1, fun O hO y => pEps_act P X hX hinv ε hO y,
    (continuous_pEps P hX ε).comp (continuous_id.smul continuous_const), hrad, ?_⟩
  rw [h1]; simp_rw [hrad]

/-- **Q4b, l. 173–175 (solution l. 520–531).** `P(Y_ε = 0) = 0`; `Y_ε/‖Y_ε‖ ∼ σ_{n-1}` and is
independent of `‖Y_ε‖`; for bounded Borel `f, k`,
`𝔼(f(Y_ε/‖Y_ε‖) k(‖Y_ε‖)) = (∫ f dσ_{n-1}) (|𝕊^{n-1}| ∫_0^∞ k(r) g_ε(r) r^{n-1} dr)`,
the second factor being `1` for `k = 1`. -/
theorem Yeps_polar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (X Z : Ω → Rn n) (hX : AEMeasurable X P)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X)
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P)
    (hXZ : IndepFun X Z P) {ε : ℝ} (hε : 0 < ε) :
    P {ω | Yeps X Z ε ω = 0} = 0 ∧
    P.map (fun ω => ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) = unifSphere n ∧
    IndepFun (fun ω => ‖Yeps X Z ε ω‖) (fun ω => ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) P ∧
    (∀ (f : Rn n → ℝ) (k : ℝ → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) →
      Measurable k → (∃ C, ∀ r, |k r| ≤ C) →
      ∫ ω, f (‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) * k ‖Yeps X Z ε ω‖ ∂P =
        (∫ u, f u ∂unifSphere n) *
          ((sphereArea n).toReal * ∫ r in Ioi (0 : ℝ), k r * gEps P X ε r * r ^ (n - 1))) ∧
    (sphereArea n).toReal * ∫ r in Ioi (0 : ℝ), 1 * gEps P X ε r * r ^ (n - 1) = 1 := by
  set Y := Yeps X Z ε
  have hYm : AEMeasurable Y P := measurable_Yeps_ae hX hZ.aemeasurable ε
  obtain ⟨-, -, hgc, -, hden⟩ := Yeps_radial_density P X Z hX hinv hZ hXZ hε
  have hgm : Measurable (fun r => ENNReal.ofReal (gEps P X ε r)) :=
    ENNReal.measurable_ofReal.comp hgc.measurable
  have hd := ProSto.Gaussian.sphereGaussianDirection_measurable (E := Rn n)
  have hprob : IsProbabilityMeasure
      ((volume : Measure (Rn n)).withDensity (fun x => ENNReal.ofReal (gEps P X ε ‖x‖))) := by
    rw [← hden]; infer_instance
  have hlaw : P.map (fun ω => ‖Y ω‖⁻¹ • Y ω) = unifSphere n := by
    change P.map (ProSto.Gaussian.sphereGaussianDirection ∘ Y) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hYm, hden]
    exact ProSto.Gaussian.sphereGaussian_radial_direction_law
      (fun r => ENNReal.ofReal (gEps P X ε r)) hgm
  have hind : IndepFun (fun ω => ‖Y ω‖) (fun ω => ‖Y ω‖⁻¹ • Y ω) P := by
    have h := indepFun_norm_dir_of_radial Y hYm (fun r => ENNReal.ofReal (gEps P X ε r)) hgm hden
    exact h
  have hgnn : ∀ r, 0 ≤ gEps P X ε r := fun r => pEps_nonneg P X ε _
  -- `𝔼 k(‖Y_ε‖)` in polar coordinates
  have hk : ∀ k : ℝ → ℝ, Measurable k → ∫ ω, k ‖Y ω‖ ∂P =
      (sphereArea n).toReal * ∫ r in Ioi (0 : ℝ), k r * gEps P X ε r * r ^ (n - 1) := by
    intro k hkm
    rw [← integral_map (φ := Y) (f := fun y : Rn n => k ‖y‖) hYm
      (hkm.comp measurable_norm).aestronglyMeasurable, hden]
    have hden' : (fun y : Rn n => ENNReal.ofReal (gEps P X ε ‖y‖)) =
        fun y => ((Real.toNNReal (gEps P X ε ‖y‖) : NNReal) : ℝ≥0∞) := rfl
    rw [hden', integral_withDensity_eq_integral_smul (by fun_prop)]
    have h2 : (fun y : Rn n => (Real.toNNReal (gEps P X ε ‖y‖)) • k ‖y‖) =
        fun y => (fun r => k r * gEps P X ε r) ‖y‖ := by
      funext y
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hgnn _), smul_eq_mul, mul_comm]
    rw [h2, integral_fun_norm_addHaar (volume : Measure (Rn n)) (fun r => k r * gEps P X ε r),
      sphereArea_eq, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_natCast, nsmul_eq_mul, smul_eq_mul, ← measureReal_def,
      mul_assoc]
    congr 2
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun r => by
      simp only [smul_eq_mul]; ring
  have hY0 : P {ω | Y ω = 0} = 0 := by
    have : {ω | Y ω = 0} = Y ⁻¹' {0} := rfl
    rw [this, ← Measure.map_apply_of_aemeasurable hYm (measurableSet_singleton 0), hden]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  have hDm : AEMeasurable (fun ω => ‖Y ω‖⁻¹ • Y ω) P := hd.comp_aemeasurable hYm
  refine ⟨hY0, hlaw, hind, ?_, ?_⟩
  · intro f k hf _ hkm _
    rw [hind.symm.integral_fun_comp_mul_comp hDm hYm.norm hf.aestronglyMeasurable
      hkm.aestronglyMeasurable, hk k hkm,
      ← integral_map (φ := fun ω => ‖Y ω‖⁻¹ • Y ω) (f := f) hDm hf.aestronglyMeasurable, hlaw]
  · rw [← hk (fun _ => 1) measurable_const]
    simp

/-- **Q4c, l. 176–177 (solution l. 532–536).** As `ε → 0⁺`: `Y_ε → X` pointwise, and since
`‖X‖ = 1`, `Y_ε/‖Y_ε‖ → X` a.s.; for every `f` continuous on `𝕊^{n-1}` (any Borel extension to
`ℝ^n`), dominated convergence gives `𝔼 f(X) = ∫ f dσ_{n-1}`; hence `X ∼ σ_{n-1}`. This
alternative proof uses only Q4a–Q4b, not the Fourier argument. -/
theorem Yeps_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (X Z : Ω → Rn n) (hX : AEMeasurable X P)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ unitSphere n)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X)
    (hZ : HasLaw Z (multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)) P)
    (hXZ : IndepFun X Z P) :
    (∀ ω, Tendsto (fun ε => Yeps X Z ε ω) (𝓝[>] 0) (𝓝 (X ω))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun ε => ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) (𝓝[>] 0) (𝓝 (X ω))) ∧
    (∀ f : Rn n → ℝ, Measurable f → ContinuousOn f (unitSphere n) →
      ∫ ω, f (X ω) ∂P = ∫ x, f x ∂unifSphere n) ∧
    P.map X = unifSphere n := by
  have hd := ProSto.Gaussian.sphereGaussianDirection_measurable (E := Rn n)
  have hconv : ∀ ω, Tendsto (fun ε => Yeps X Z ε ω) (𝓝[>] 0) (𝓝 (X ω)) := by
    intro ω
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have : Tendsto (fun ε : ℝ => X ω + ε • Z ω) (𝓝 0) (𝓝 (X ω + (0 : ℝ) • Z ω)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa [Yeps] using this
  have hdirconv : ∀ ω, X ω ∈ unitSphere n →
      Tendsto (fun ε => ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) (𝓝[>] 0) (𝓝 (X ω)) := by
    intro ω hω
    have hne : X ω ≠ 0 := by
      intro h; rw [h] at hω; simp [unitSphere] at hω
    have hc : ContinuousAt (fun x : Rn n => ‖x‖⁻¹ • x) (X ω) :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hne)).smul continuousAt_id
    have := hc.tendsto.comp (hconv ω)
    rwa [show ‖X ω‖⁻¹ • X ω = X ω from dir_of_mem_sphere hω] at this
  have hint : ∀ f : Rn n → ℝ, Measurable f → ContinuousOn f (unitSphere n) →
      ∫ ω, f (X ω) ∂P = ∫ x, f x ∂unifSphere n := by
    intro f hf hfc
    obtain ⟨C, hC⟩ := (show IsCompact (unitSphere n) by
      rw [unitSphere_eq]; exact isCompact_sphere 0 1).exists_bound_of_continuousOn hfc
    have hlim : Tendsto (fun ε => ∫ ω, f (‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) ∂P) (𝓝[>] 0)
        (𝓝 (∫ ω, f (X ω) ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
        (integrable_const C) ?_
      · exact Filter.Eventually.of_forall fun ε =>
          ((hf.comp hd).comp_aemeasurable (measurable_Yeps_ae hX hZ.aemeasurable ε)).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have h0 := (Yeps_polar P X Z hX hinv hZ hXZ (show 0 < ε from hε)).1
        filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with ω hω
        exact hC _ (norm_dir_of_ne_zero hω)
      · filter_upwards [hXs] with ω hω
        have hne : X ω ≠ 0 := by
          intro h; rw [h] at hω; simp [unitSphere] at hω
        have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω ∈ unitSphere n :=
          ((hconv ω).eventually_ne hne).mono fun ε hε => norm_dir_of_ne_zero hε
        exact (hfc _ hω).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hdirconv ω hω, hev⟩)
    have hconst : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∫ ω, f (‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) ∂P = ∫ x, f x ∂unifSphere n := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hlaw := (Yeps_polar P X Z hX hinv hZ hXZ (show 0 < ε from hε)).2.1
      rw [← hlaw, integral_map (φ := fun ω => ‖Yeps X Z ε ω‖⁻¹ • Yeps X Z ε ω) (f := f)
        ((hd.comp_aemeasurable (measurable_Yeps_ae hX hZ.aemeasurable ε)))
        hf.aestronglyMeasurable]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun ε h => h.symm))
  refine ⟨hconv, ?_, hint, ?_⟩
  · filter_upwards [hXs] with ω hω using hdirconv ω hω
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hX g.continuous.aestronglyMeasurable]
    exact hint g g.continuous.measurable g.continuous.continuousOn
