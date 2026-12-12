import ProSto.Gaussian.SphereGaussianSurfaceSupport
import ProSto.Gaussian.GaussianIsotropicFullSourceTheorem
import ProSto.Gaussian.SourceChiSquareLawAndMean
import ProSto.Gaussian.CochranAffineStandardization
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Partiel 2026–2027, exercise « Loi uniforme sur la sphère : caractérisation par invariance »

Source: `partiel-prosto-2026-2027.tex`, statement l. 139–183, solution l. 472–548
(question 4 is in `SourceV2Partiel2627Ex3SphereSmoothing`).

Conventions. `ℝ^n` is `EuclideanSpace ℝ (Fin n)`; `𝕆_n`, `SO_n` are the literal matrix sets
`{O | Oᵀ O = 1}`, `{O ∈ 𝕆_n | det O = 1}` acting by `x ↦ O x` (`Matrix.toEuclideanLin`);
`σ_{n-1}` is the normalized surface measure built from Mathlib's `Measure.toSphere`
(`ProSto.Gaussian.sphereGaussianUnitSurfaceLaw`), regarded as a measure on `ℝ^n`;
`|𝕊^{n-1}|` is the total mass of `Measure.toSphere`. The direction `x/‖x‖` is
`‖x‖⁻¹ • x` (value `0` at `0`, a null event wherever it is used; this is proved). The standing
hypothesis « `X` à valeurs dans `𝕊^{n-1}` » is taken almost surely (weaker than everywhere).
`n ≥ 1` is `[NeZero n]`.
-/

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal

noncomputable section

namespace ProSto.Exams.Partiel2627Sphere

/-- Shorthand for the Euclidean space `ℝ^n`. -/
abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `𝕊^{n-1} = {x ∈ ℝ^n : ‖x‖ = 1}` (partiel-prosto-2026-2027.tex l. 142). -/
def unitSphere (n : ℕ) : Set (Rn n) := {x | ‖x‖ = 1}

/-- `𝕆_n = {O ∈ M_n(ℝ) : Oᵀ O = I_n}` (l. 143). -/
def orthMat (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {O | O.transpose * O = 1}

/-- `SO_n = {O ∈ 𝕆_n : det O = 1}` (l. 144). -/
def specOrthMat (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) := {O | O ∈ orthMat n ∧ O.det = 1}

/-- The action `x ↦ O x` of a matrix on `ℝ^n`. -/
def act {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (x : Rn n) : Rn n := Matrix.toEuclideanLin O x

/-- `σ_{n-1}`: the normalized surface measure of the unit sphere, as a measure on `ℝ^n`
(the project's `sphereGaussianUnitSurfaceLaw`, built from Mathlib's `Measure.toSphere`). -/
abbrev unifSphere (n : ℕ) : Measure (Rn n) :=
  ProSto.Gaussian.sphereGaussianUnitSurfaceLaw (Rn n)

/-- The direction `x ↦ x/‖x‖` (`0 ↦ 0`, a null set in every use below). -/
abbrev dir {n : ℕ} (x : Rn n) : Rn n := ProSto.Gaussian.sphereGaussianDirection x

/-- The area `|𝕊^{n-1}|` of the sphere: total mass of Mathlib's surface measure. -/
def sphereArea (n : ℕ) : ℝ≥0∞ := (volume : Measure (Rn n)).toSphere univ

theorem unitSphere_eq (n : ℕ) : unitSphere n = Metric.sphere (0 : Rn n) 1 := by
  ext x; simp [unitSphere]

theorem orthMat_eq_orthogonalGroup (n : ℕ) :
    orthMat n = (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  ext O
  simp only [orthMat, Set.mem_ofPred_eq, SetLike.mem_coe, Matrix.mem_orthogonalGroup_iff']

theorem act_apply {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (x : Rn n) :
    act O x = Matrix.toEuclideanLin O x := rfl

theorem act_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (x : Rn n) :
    act (A * B) x = act A (act B x) := by
  simp [act]

theorem act_one {n : ℕ} (x : Rn n) : act (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  simp [act]

theorem inner_act_act {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n)
    (x y : Rn n) : inner ℝ (act O x) (act O y) = inner ℝ x y := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint O
  rw [act, act, ← LinearMap.adjoint_inner_right, ← h]
  congr 1
  have h2 : act (O.transpose * O) y = y := by rw [show O.transpose * O = 1 from hO, act_one]
  rw [act_mul] at h2
  simpa [act, Matrix.conjTranspose_eq_transpose_of_trivial] using h2

theorem orthMat_mul_transpose {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) :
    O * O.transpose = 1 := mul_eq_one_comm.mp hO

theorem norm_act {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) (x : Rn n) :
    ‖act O x‖ = ‖x‖ := by
  have h := inner_act_act hO x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The linear isometry equivalence `x ↦ O x` attached to `O ∈ 𝕆_n`. -/
def isoOf {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O ∈ orthMat n) : Rn n ≃ₗᵢ[ℝ] Rn n where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin O)
    (Matrix.toEuclideanLin O.transpose)
    (LinearMap.ext fun x => by
      change act O (act O.transpose x) = x
      rw [← act_mul, orthMat_mul_transpose hO, act_one])
    (LinearMap.ext fun x => by
      change act O.transpose (act O x) = x
      rw [← act_mul, show O.transpose * O = 1 from hO, act_one])
  norm_map' x := norm_act hO x

@[simp] theorem isoOf_apply {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O ∈ orthMat n)
    (x : Rn n) : isoOf O hO x = act O x := rfl

/-- The matrix (in the canonical basis) of a linear isometry equivalence. -/
def matOf {n : ℕ} (L : Rn n ≃ₗᵢ[ℝ] Rn n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm L.toLinearEquiv.toLinearMap

@[simp] theorem act_matOf {n : ℕ} (L : Rn n ≃ₗᵢ[ℝ] Rn n) (x : Rn n) : act (matOf L) x = L x := by
  simp [act, matOf]

theorem inner_act_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (z y : Rn n) :
    inner ℝ (act M.transpose z) y = inner ℝ z (act M y) := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [act, act, h, LinearMap.adjoint_inner_left]

theorem matOf_mem {n : ℕ} (L : Rn n ≃ₗᵢ[ℝ] Rn n) : matOf L ∈ orthMat n := by
  change (matOf L).transpose * matOf L = 1
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  change act ((matOf L).transpose * matOf L) x = act 1 x
  rw [act_one, act_mul]
  apply ext_inner_right ℝ
  intro y
  rw [inner_act_transpose, act_matOf, act_matOf, L.inner_map_map]

theorem det_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (Matrix.toEuclideanLin M) = M.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem det_matOf {n : ℕ} (L : Rn n ≃ₗᵢ[ℝ] Rn n) :
    (matOf L).det = LinearMap.det L.toLinearEquiv.toLinearMap := by
  rw [← det_toEuclideanLin, matOf, LinearEquiv.apply_symm_apply]

/-- Invariance under every matrix of `𝕆_n` is invariance under every linear isometry. -/
theorem forall_orthMat_iff {n : ℕ} (p : (Rn n → Rn n) → Prop) :
    (∀ O ∈ orthMat n, p (act O)) ↔ ∀ L : Rn n ≃ₗᵢ[ℝ] Rn n, p L := by
  constructor
  · intro h L
    have := h (matOf L) (matOf_mem L)
    rwa [show act (matOf L) = L from funext (act_matOf L)] at this
  · intro h O hO
    exact h (isoOf O hO)

theorem one_mem_specOrthMat (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ specOrthMat n :=
  ⟨by simp [orthMat], by simp⟩

/-- **Q2 (transitivity), l. 159 and l. 487–490.** `𝕆_n` acts transitively on `𝕊^{n-1}`. -/
theorem orthMat_transitive {n : ℕ} {u v : Rn n} (hu : u ∈ unitSphere n) (hv : v ∈ unitSphere n) :
    ∃ O ∈ orthMat n, act O u = v := by
  have h : ‖u‖ = ‖v‖ := by rw [show ‖u‖ = 1 from hu, show ‖v‖ = 1 from hv]
  refine ⟨matOf (ℝ ∙ (u - v))ᗮ.reflection, matOf_mem _, ?_⟩
  rw [act_matOf]
  exact Submodule.reflection_sub h

theorem det_reflection_line {n : ℕ} {w : Rn n} (hw : w ≠ 0) :
    LinearMap.det (ℝ ∙ w)ᗮ.reflection.toLinearEquiv.toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hw]
  norm_num

/-- **Q5 (transitivity of `SO_n` for `n ≥ 2`), l. 538–541.** -/
theorem specOrthMat_transitive {n : ℕ} (hn : 2 ≤ n) {u v : Rn n} (hu : u ∈ unitSphere n)
    (hv : v ∈ unitSphere n) : ∃ O ∈ specOrthMat n, act O u = v := by
  by_cases huv : u = v
  · exact ⟨1, one_mem_specOrthMat n, by rw [act_one, huv]⟩
  have h : ‖u‖ = ‖v‖ := by rw [show ‖u‖ = 1 from hu, show ‖v‖ = 1 from hv]
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0] at hv; simp [unitSphere] at hv
  -- a nonzero vector orthogonal to `v` (here `n ≥ 2` is used)
  have hrank : Module.finrank ℝ (ℝ ∙ v) + Module.finrank ℝ (ℝ ∙ v)ᗮ = n := by
    rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  rw [finrank_span_singleton hv0] at hrank
  have hne : (ℝ ∙ v)ᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hrank
    omega
  obtain ⟨w, hwmem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let R := (ℝ ∙ (u - v))ᗮ.reflection
  let R' := (ℝ ∙ w)ᗮ.reflection
  have hR : R u = v := Submodule.reflection_sub h
  have hR' : R' v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hwmem
    rw [real_inner_comm]; exact hwmem
  let L := R.trans R'
  refine ⟨matOf L, ⟨matOf_mem L, ?_⟩, ?_⟩
  · rw [det_matOf]
    have : L.toLinearEquiv.toLinearMap = R'.toLinearEquiv.toLinearMap ∘ₗ R.toLinearEquiv.toLinearMap :=
      rfl
    rw [this, LinearMap.det_comp, det_reflection_line hw0,
      det_reflection_line (sub_ne_zero.mpr huv)]
    norm_num
  · rw [act_matOf]
    change R' (R u) = v
    rw [hR, hR']

/-! ### Direction, isometries and invariance of `σ_{n-1}` -/

theorem measurable_act {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) : Measurable (act O) := by
  unfold act
  exact (Matrix.toEuclideanLin O).continuous_of_finiteDimensional.measurable

theorem dir_act {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) (x : Rn n) :
    dir (act O x) = act O (dir x) := by
  simp only [dir, ProSto.Gaussian.sphereGaussianDirection]
  rw [norm_act hO]
  simp [act, map_smul]

theorem dir_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (x : Rn n) : dir (c • x) = dir x := by
  simp only [dir, ProSto.Gaussian.sphereGaussianDirection, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, smul_smul, mul_inv_rev]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem norm_dir_of_ne_zero {n : ℕ} {x : Rn n} (hx : x ≠ 0) : ‖dir x‖ = 1 := by
  simp only [dir, ProSto.Gaussian.sphereGaussianDirection, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem dir_of_mem_sphere {n : ℕ} {x : Rn n} (hx : ‖x‖ = 1) : dir x = x := by
  simp [dir, ProSto.Gaussian.sphereGaussianDirection, hx]

theorem unifSphere_eq_map_stdGaussian (n : ℕ) [NeZero n] :
    unifSphere n = (stdGaussian (Rn n)).map dir :=
  (ProSto.Gaussian.sphereGaussian_standard_direction_law n).symm

instance unifSphere_isProbability (n : ℕ) [NeZero n] : IsProbabilityMeasure (unifSphere n) := by
  rw [unifSphere_eq_map_stdGaussian]
  infer_instance

theorem unifSphere_ae_mem (n : ℕ) : ∀ᵐ x ∂unifSphere n, x ∈ unitSphere n :=
  ProSto.Gaussian.sphereGaussian_unit_surface_norm_ae (E := Rn n)

/-- **Q2a, l. 158 and l. 485–487.** `σ_{n-1}` is invariant under `𝕆_n`. -/
theorem unifSphere_map_act (n : ℕ) [NeZero n] {O : Matrix (Fin n) (Fin n) ℝ}
    (hO : O ∈ orthMat n) : (unifSphere n).map (act O) = unifSphere n := by
  have hd := ProSto.Gaussian.sphereGaussianDirection_measurable (E := Rn n)
  rw [unifSphere_eq_map_stdGaussian, Measure.map_map (measurable_act O) hd]
  have hfun : act O ∘ dir = dir ∘ (isoOf O hO) := by
    funext x; simp [dir_act hO]
  rw [hfun, ← Measure.map_map hd (isoOf O hO).continuous.measurable, stdGaussian_map]

/-! ### Radial densities: the direction is uniform and independent of the norm -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Polar factorization for a radial density: the norm and the direction of a random vector
whose law has a density `f(‖x‖)` are independent (the computation of l. 522–531). -/
theorem indepFun_norm_dir_of_radial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (Y : Ω → E) (hY : AEMeasurable Y P) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hlaw : P.map Y = volume.withDensity (fun x => f ‖x‖)) :
    IndepFun (fun ω => ‖Y ω‖) (fun ω => ProSto.Gaussian.sphereGaussianDirection (Y ω)) P := by
  have hd := ProSto.Gaussian.sphereGaussianDirection_measurable (E := E)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  set ν : Measure E := volume.withDensity (fun x => f ‖x‖)
  have hA : ∀ A : Set E, MeasurableSet A → P (Y ⁻¹' A) = ν A := fun A hA => by
    rw [← hlaw, Measure.map_apply_of_aemeasurable hY hA]
  have hs' : MeasurableSet ((fun x : E => ‖x‖) ⁻¹' s) := measurable_norm hs
  have ht' : MeasurableSet (ProSto.Gaussian.sphereGaussianDirection ⁻¹' t) := hd ht
  have key : ∀ (H : E → ℝ≥0∞) (F : ℝ → ℝ≥0∞), Measurable H → Measurable F →
      (∫⁻ x, H (ProSto.Gaussian.sphereGaussianDirection x) * F ‖x‖ ∂volume) =
        (∫⁻ θ : sphere (0 : E) 1, H θ ∂(volume : Measure E).toSphere) *
        (∫⁻ r : Ioi (0 : ℝ), F r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) :=
    fun H F hH hF => ProSto.Gaussian.sphereGaussian_polar_lintegral F hF H hH
  have hνA : ∀ (A : Set E), MeasurableSet A → ν A = ∫⁻ x, A.indicator (fun x => f ‖x‖) x := by
    intro A hA
    rw [withDensity_apply _ hA, lintegral_indicator hA]
  have hmeas1 : Measurable (t.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator ht
  have hmeasf : Measurable (s.indicator f) := hf.indicator hs
  have e1 : ν ((fun x : E => ‖x‖) ⁻¹' s ∩ ProSto.Gaussian.sphereGaussianDirection ⁻¹' t) =
      (∫⁻ θ : sphere (0 : E) 1, t.indicator 1 θ ∂(volume : Measure E).toSphere) *
      (∫⁻ r : Ioi (0 : ℝ), s.indicator f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    rw [hνA _ (hs'.inter ht'), ← key _ _ hmeas1 hmeasf]
    apply lintegral_congr; intro x
    by_cases h1 : ‖x‖ ∈ s <;> by_cases h2 : ProSto.Gaussian.sphereGaussianDirection x ∈ t <;>
      simp [h1, h2]
  have e2 : ν ((fun x : E => ‖x‖) ⁻¹' s) =
      (∫⁻ θ : sphere (0 : E) 1, (1 : E → ℝ≥0∞) θ ∂(volume : Measure E).toSphere) *
      (∫⁻ r : Ioi (0 : ℝ), s.indicator f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    rw [hνA _ hs', ← key _ _ measurable_one hmeasf]
    apply lintegral_congr; intro x
    by_cases h1 : ‖x‖ ∈ s <;> simp [h1]
  have e3 : ν (ProSto.Gaussian.sphereGaussianDirection ⁻¹' t) =
      (∫⁻ θ : sphere (0 : E) 1, t.indicator 1 θ ∂(volume : Measure E).toSphere) *
      (∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    rw [hνA _ ht', ← key _ _ hmeas1 hf]
    apply lintegral_congr; intro x
    by_cases h2 : ProSto.Gaussian.sphereGaussianDirection x ∈ t <;> simp [h2]
  have e4 : (1 : ℝ≥0∞) =
      (∫⁻ θ : sphere (0 : E) 1, (1 : E → ℝ≥0∞) θ ∂(volume : Measure E).toSphere) *
      (∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
    rw [← key _ _ measurable_one hf]
    have : ν univ = 1 := by rw [← hlaw]; exact measure_univ
    rw [← this, hνA _ MeasurableSet.univ]
    simp
  rw [show (fun ω => ‖Y ω‖) ⁻¹' s ∩ (fun ω => ProSto.Gaussian.sphereGaussianDirection (Y ω)) ⁻¹' t
      = Y ⁻¹' ((fun x : E => ‖x‖) ⁻¹' s ∩ ProSto.Gaussian.sphereGaussianDirection ⁻¹' t) from rfl,
    show (fun ω => ‖Y ω‖) ⁻¹' s = Y ⁻¹' ((fun x : E => ‖x‖) ⁻¹' s) from rfl,
    show (fun ω => ProSto.Gaussian.sphereGaussianDirection (Y ω)) ⁻¹' t
      = Y ⁻¹' (ProSto.Gaussian.sphereGaussianDirection ⁻¹' t) from rfl,
    hA _ (hs'.inter ht'), hA _ hs', hA _ ht', e1, e2, e3]
  set a := (∫⁻ θ : sphere (0 : E) 1, t.indicator 1 θ ∂(volume : Measure E).toSphere)
  set b := (∫⁻ r : Ioi (0 : ℝ), s.indicator f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  set c := (∫⁻ θ : sphere (0 : E) 1, (1 : E → ℝ≥0∞) θ ∂(volume : Measure E).toSphere)
  set d := (∫⁻ r : Ioi (0 : ℝ), f r ∂Measure.volumeIoiPow (Module.finrank ℝ E - 1))
  calc a * b = a * b * (c * d) := by rw [← e4, mul_one]
    _ = c * b * (a * d) := by ring

end Radial

/-! ### Q1: the isotropic Gaussian vector -/

/-- The radial profile of the standard Gaussian density on `ℝ^n`. -/
def stdRadial (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (-r ^ 2 / 2))

theorem measurable_stdRadial (n : ℕ) : Measurable (stdRadial n) := by
  unfold stdRadial; fun_prop

theorem stdGaussian_eq_radial (n : ℕ) :
    stdGaussian (Rn n) = volume.withDensity (fun x => stdRadial n ‖x‖) := by
  simpa [ProSto.Gaussian.maxwellGaussianProductEuclidean, map_pi_eq_stdGaussian, stdRadial] using
    ProSto.Gaussian.maxwellGaussianProductEuclidean_density n 1 one_ne_zero

theorem isoCov_posSemidef (n : ℕ) (σ : ℝ) :
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (sq_nonneg σ)

/-- **Q1, l. 153–157 (and solution l. 475–481).** For `Z ∼ N(0, σ² I_n)`, `σ > 0`, `n ≥ 1`:
`OZ` has the law of `Z` for every `O ∈ 𝕆_n`; `Z ≠ 0` a.s. (so `Z/‖Z‖` is a.s. well defined);
`‖Z‖` and `Z/‖Z‖` are independent; `‖Z‖²/σ² ∼ χ²(n)`; and `Z/‖Z‖ ∼ σ_{n-1}`. -/
theorem gaussian_isotropic_sphere {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (Z : Ω → Rn n) (σ : ℝ) (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    (∀ O ∈ orthMat n, P.map (fun ω => act O (Z ω)) = P.map Z) ∧
    P {ω | Z ω = 0} = 0 ∧
    IndepFun (fun ω => ‖Z ω‖) (fun ω => ‖Z ω‖⁻¹ • Z ω) P ∧
    HasLaw (fun ω => ‖Z ω‖ ^ 2 / σ ^ 2) (ProSto.Gaussian.chiSquareLaw n) P ∧
    P.map (fun ω => ‖Z ω‖⁻¹ • Z ω) = unifSphere n := by
  have hd := ProSto.Gaussian.sphereGaussianDirection_measurable (E := Rn n)
  have hinvU := ((ProSto.Gaussian.gaussianIsotropic_full_source P Z 0 _
    (isoCov_posSemidef n σ) hZ).2.2.1).mpr ⟨rfl, σ, hσ.le, rfl⟩
  -- the standardized vector `W = Z/σ`
  set W : Ω → Rn n := fun ω => σ⁻¹ • Z ω with hWdef
  have hW : HasLaw W (stdGaussian (Rn n)) P := by
    have hs := ProSto.Gaussian.multivariateGaussian_isotropic_standardize (0 : Rn n) σ hσ
    simp only [sub_zero] at hs
    rw [← hs]
    exact (hasLaw_map (by fun_prop)).comp hZ
  have hdirW : (fun ω => ‖Z ω‖⁻¹ • Z ω) = fun ω => dir (W ω) := by
    funext ω
    exact (dir_smul_pos (inv_pos.mpr hσ) (Z ω)).symm
  have hnormW : (fun ω => ‖Z ω‖) = (fun r => σ * r) ∘ (fun ω => ‖W ω‖) := by
    funext ω
    simp only [Function.comp, hWdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hσ]
    rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have hden := stdGaussian_eq_radial n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro O hO
    exact hinvU (isoOf O hO)
  · have h0 : {ω | Z ω = 0} = W ⁻¹' {0} := by
      ext ω
      simp [hWdef, hσ.ne']
    rw [h0, ← Measure.map_apply_of_aemeasurable hW.aemeasurable (measurableSet_singleton 0),
      hW.map_eq, hden]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton 0)
  · have h1 := indepFun_norm_dir_of_radial W hW.aemeasurable (stdRadial n)
      (measurable_stdRadial n) (hW.map_eq.trans hden)
    have h2 := h1.comp (φ := fun r : ℝ => σ * r) (ψ := id) (measurable_const_mul σ) measurable_id
    rw [hdirW, hnormW]
    exact h2
  · have hc : (fun ω => ‖Z ω‖ ^ 2 / σ ^ 2) = fun ω => ‖W ω‖ ^ 2 := by
      funext ω
      simp only [hWdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hσ]
      field_simp
    rw [hc]
    exact ProSto.Gaussian.standard_gaussian_norm_sq_hasLaw
      (by rw [multivariateGaussian_zero_one]; exact hW)
  · rw [hdirW, unifSphere_eq_map_stdGaussian, ← hW.map_eq,
      AEMeasurable.map_map_of_aemeasurable hd.aemeasurable hW.aemeasurable]
    rfl

/-! ### Q3: Fourier proof of the uniqueness -/

theorem act_smul {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Rn n) :
    act O (c • x) = c • act O x := by
  simp only [act, map_smul]

theorem charFun_act {n : ℕ} {ν : Measure (Rn n)} [IsFiniteMeasure ν]
    {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) (hν : ν.map (act O) = ν) (t : Rn n) :
    charFun ν (act O t) = charFun ν t := by
  calc charFun ν (act O t) = charFun (ν.map (act O)) (act O t) := by rw [hν]
    _ = charFun ν t := by
      rw [charFun_apply, integral_map (measurable_act O).aemeasurable (by fun_prop),
        charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      try dsimp only
      rw [inner_act_act hO]

theorem smul_dir_self {n : ℕ} {s : Rn n} (hs : s ≠ 0) : ‖s‖ • dir s = s := by
  simp only [dir, ProSto.Gaussian.sphereGaussianDirection, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul]

/-- A law invariant under a family `S ⊆ 𝕆_n` acting transitively on the sphere has a radial
characteristic function (l. 491–493). -/
theorem charFun_radial {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hS : S ⊆ orthMat n)
    (htr : ∀ u v, u ∈ unitSphere n → v ∈ unitSphere n → ∃ O ∈ S, act O u = v)
    {ν : Measure (Rn n)} [IsFiniteMeasure ν] (hν : ∀ O ∈ S, ν.map (act O) = ν)
    {s t : Rn n} (h : ‖s‖ = ‖t‖) : charFun ν s = charFun ν t := by
  by_cases hs : s = 0
  · have ht : t = 0 := by rw [hs, norm_zero] at h; exact norm_eq_zero.mp h.symm
    rw [hs, ht]
  have ht : t ≠ 0 := fun h0 => hs (norm_eq_zero.mp (h.trans (by rw [h0, norm_zero])))
  obtain ⟨O, hOS, hO⟩ := htr (dir s) (dir t) (norm_dir_of_ne_zero hs) (norm_dir_of_ne_zero ht)
  have hst : act O s = t := by
    rw [← smul_dir_self hs, act_smul, hO, h, smul_dir_self ht]
  rw [← hst, charFun_act (hS hOS) (hν O hOS)]

/-- The integrand `(u, x) ↦ e^{i r ⟨u, x⟩}`. -/
def expInner {n : ℕ} (r : ℝ) (p : Rn n × Rn n) : ℂ :=
  Complex.exp (((r * inner ℝ p.1 p.2 : ℝ) : ℂ) * Complex.I)

theorem continuous_expInner {n : ℕ} (r : ℝ) : Continuous (expInner (n := n) r) := by
  unfold expInner; fun_prop

theorem integrable_expInner {n : ℕ} (r : ℝ) (ν₁ ν₂ : Measure (Rn n)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] : Integrable (expInner r) (ν₁.prod ν₂) := by
  refine Integrable.of_bound (continuous_expInner r).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => ?_)
  rw [expInner, Complex.norm_exp_ofReal_mul_I]

/-- Conditioning on the first coordinate (Fubini). -/
theorem integral_expInner_fst {n : ℕ} (r : ℝ) (ν₁ ν₂ : Measure (Rn n)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] :
    ∫ p, expInner r p ∂(ν₁.prod ν₂) = ∫ u, charFun ν₂ (r • u) ∂ν₁ := by
  rw [integral_prod _ (integrable_expInner r ν₁ ν₂)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_); try dsimp only
  rw [charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); try dsimp only
  rw [expInner, real_inner_smul_right, real_inner_comm]

/-- Conditioning on the second coordinate (Fubini). -/
theorem integral_expInner_snd {n : ℕ} (r : ℝ) (ν₁ ν₂ : Measure (Rn n)) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] :
    ∫ p, expInner r p ∂(ν₁.prod ν₂) = ∫ x, charFun ν₁ (r • x) ∂ν₂ := by
  rw [integral_prod_symm _ (integrable_expInner r ν₁ ν₂)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); try dsimp only
  rw [charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun u => ?_); try dsimp only
  rw [expInner, real_inner_smul_right]

theorem integral_charFun_sphere {n : ℕ} (ν ν' : Measure (Rn n)) [IsFiniteMeasure ν]
    [IsProbabilityMeasure ν']
    (hrad : ∀ s t : Rn n, ‖s‖ = ‖t‖ → charFun ν s = charFun ν t)
    (hsph : ∀ᵐ u ∂ν', u ∈ unitSphere n) {e : Rn n} (he : e ∈ unitSphere n) (r : ℝ) :
    ∫ u, charFun ν (r • u) ∂ν' = charFun ν (r • e) := by
  have : ∀ᵐ u ∂ν', charFun ν (r • u) = charFun ν (r • e) := by
    filter_upwards [hsph] with u hu
    apply hrad
    rw [norm_smul, norm_smul, show ‖u‖ = 1 from hu, show ‖e‖ = 1 from he]
  rw [integral_congr_ae this, integral_const]
  simp

/-- The canonical unit vector `e₁`. -/
def e₁ (n : ℕ) [NeZero n] : Rn n := EuclideanSpace.single 0 1

theorem e₁_mem (n : ℕ) [NeZero n] : e₁ n ∈ unitSphere n := by
  simp [e₁, unitSphere]

theorem norm_smul_e₁ (n : ℕ) [NeZero n] (t : Rn n) : ‖‖t‖ • e₁ n‖ = ‖t‖ := by
  rw [norm_smul, show ‖e₁ n‖ = 1 from e₁_mem n, mul_one, norm_norm]

/-- **Uniqueness (Q3/Q5 core).** Let `S ⊆ 𝕆_n` act transitively on `𝕊^{n-1}`. A probability
law carried by `𝕊^{n-1}` and invariant under `S` is `σ_{n-1}`. -/
theorem eq_unifSphere_of_invariant {n : ℕ} [NeZero n] (S : Set (Matrix (Fin n) (Fin n) ℝ))
    (hS : S ⊆ orthMat n)
    (htr : ∀ u v, u ∈ unitSphere n → v ∈ unitSphere n → ∃ O ∈ S, act O u = v)
    (μ : Measure (Rn n)) [IsProbabilityMeasure μ] (hμ : ∀ O ∈ S, μ.map (act O) = μ)
    (hsph : ∀ᵐ x ∂μ, x ∈ unitSphere n) : μ = unifSphere n := by
  have hradμ : ∀ s t : Rn n, ‖s‖ = ‖t‖ → charFun μ s = charFun μ t :=
    fun s t h => charFun_radial S hS htr hμ h
  have hradσ : ∀ s t : Rn n, ‖s‖ = ‖t‖ → charFun (unifSphere n) s = charFun (unifSphere n) t :=
    fun s t h => charFun_radial S hS htr (fun O hO => unifSphere_map_act n (hS hO)) h
  have key : ∀ r : ℝ, charFun μ (r • e₁ n) = charFun (unifSphere n) (r • e₁ n) := by
    intro r
    rw [← integral_charFun_sphere μ (unifSphere n) hradμ (unifSphere_ae_mem n) (e₁_mem n) r,
      ← integral_expInner_fst, integral_expInner_snd,
      integral_charFun_sphere (unifSphere n) μ hradσ hsph (e₁_mem n) r]
  apply Measure.ext_of_charFun
  funext t
  rw [hradμ t (‖t‖ • e₁ n) (norm_smul_e₁ n t).symm, key,
    hradσ (‖t‖ • e₁ n) t (norm_smul_e₁ n t)]

/-! ### Random-variable statements of Q2, Q3, Q5 -/

/-- `φ_Y(t) = 𝔼(e^{i⟨t, Y⟩})` for a random vector `Y` (l. 161). -/
def phi {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (Y : Ω → Rn n) (t : Rn n) : ℂ :=
  ∫ ω, Complex.exp (((inner ℝ t (Y ω) : ℝ) : ℂ) * Complex.I) ∂P

theorem phi_eq_charFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} {Y : Ω → Rn n}
    (hY : AEMeasurable Y P) : phi P Y = charFun (P.map Y) := by
  funext t
  rw [phi, charFun_apply, integral_map hY (by fun_prop)]
  congr 1; funext ω
  rw [real_inner_comm]

theorem measurableSet_unitSphere (n : ℕ) : MeasurableSet (unitSphere n) := by
  rw [unitSphere_eq]; exact isClosed_sphere.measurableSet

theorem map_act_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {X : Ω → Rn n}
    (hX : AEMeasurable X P) (O : Matrix (Fin n) (Fin n) ℝ) :
    P.map (fun ω => act O (X ω)) = (P.map X).map (act O) :=
  (AEMeasurable.map_map_of_aemeasurable (measurable_act O).aemeasurable hX).symm

theorem ae_map_unitSphere {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → Rn n} (hX : AEMeasurable X P) (hXs : ∀ᵐ ω ∂P, X ω ∈ unitSphere n) :
    ∀ᵐ x ∂(P.map X), x ∈ unitSphere n :=
  (ae_map_iff hX (measurableSet_unitSphere n)).2 hXs

theorem transpose_mem_orthMat {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) :
    O.transpose ∈ orthMat n := by
  change O.transpose.transpose * O.transpose = 1
  rw [Matrix.transpose_transpose]; exact orthMat_mul_transpose hO

/-- `𝔼(e^{i r⟨U, x⟩}) = φ_U(r x)` (the law of `U` only). -/
theorem integral_exp_inner_fixed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    {U : Ω → Rn n} (hU : AEMeasurable U P) (r : ℝ) (x : Rn n) :
    ∫ ω, Complex.exp (((r * inner ℝ (U ω) x : ℝ) : ℂ) * Complex.I) ∂P =
      charFun (P.map U) (r • x) := by
  rw [charFun_apply, integral_map hU (by fun_prop)]
  congr 1; funext ω
  rw [real_inner_smul_right]

/-- Independence: `𝔼(e^{i r⟨U, X⟩})` is the integral of `e^{i r ⟨u, x⟩}` against the product law. -/
theorem integral_exp_inner_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} {U X : Ω → Rn n} (hU : AEMeasurable U P)
    (hX : AEMeasurable X P) (hUX : IndepFun U X P) (r : ℝ) :
    ∫ ω, Complex.exp (((r * inner ℝ (U ω) (X ω) : ℝ) : ℂ) * Complex.I) ∂P =
      ∫ p, expInner r p ∂((P.map U).prod (P.map X)) := by
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hU hX).1 hUX,
    integral_map (hU.prodMk hX) (continuous_expInner r).aestronglyMeasurable]
  rfl

/-- **Q3, l. 160–165, with the solution l. 491–507.** Let `X` be a random vector carried by
`𝕊^{n-1}` whose law is invariant under `𝕆_n`, and `U ∼ σ_{n-1}` independent of `X`. Then
`φ_X(Oᵀt) = φ_X(t)`; `φ_X(t) = h(‖t‖)` with `h(r) = φ_X(r e₁)`; for `r ≥ 0`,
conditioning on `U` gives `𝔼 e^{ir⟨U,X⟩} = ∫ φ_X(ru) dσ_{n-1}(u) = h(r)`, conditioning on
`X` gives (for `‖x‖ = 1`) `𝔼 e^{ir⟨U,x⟩} = 𝔼 e^{ir⟨U,e₁⟩} = φ_U(re₁)` and so
`𝔼 e^{ir⟨U,X⟩} = φ_U(re₁)`; hence `h(r) = φ_U(re₁)`, `φ_U` is radial, `φ_X = φ_U` and
`X ∼ σ_{n-1}`. -/
theorem sphere_fourier_uniqueness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (X U : Ω → Rn n) (hX : AEMeasurable X P)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ unitSphere n)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X)
    (hU : HasLaw U (unifSphere n) P) (hUX : IndepFun U X P) :
    (∀ O ∈ orthMat n, ∀ t, phi P X (act O.transpose t) = phi P X t) ∧
    (∀ t, phi P X t = phi P X (‖t‖ • e₁ n)) ∧
    (∀ r : ℝ, 0 ≤ r →
      (∫ ω, Complex.exp (((r * inner ℝ (U ω) (X ω) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ u, phi P X (r • u) ∂unifSphere n) ∧
      (∫ u, phi P X (r • u) ∂unifSphere n = phi P X (r • e₁ n)) ∧
      (∀ x ∈ unitSphere n,
        ∫ ω, Complex.exp (((r * inner ℝ (U ω) x : ℝ) : ℂ) * Complex.I) ∂P =
          ∫ ω, Complex.exp (((r * inner ℝ (U ω) (e₁ n) : ℝ) : ℂ) * Complex.I) ∂P) ∧
      (∫ ω, Complex.exp (((r * inner ℝ (U ω) (e₁ n) : ℝ) : ℂ) * Complex.I) ∂P =
        phi P U (r • e₁ n)) ∧
      (∫ ω, Complex.exp (((r * inner ℝ (U ω) (X ω) : ℝ) : ℂ) * Complex.I) ∂P =
        phi P U (r • e₁ n)) ∧
      phi P X (r • e₁ n) = phi P U (r • e₁ n)) ∧
    (∀ t, phi P U t = phi P U (‖t‖ • e₁ n)) ∧
    phi P X = phi P U ∧
    P.map X = unifSphere n := by
  set μ := P.map X with hμdef
  have hμinv : ∀ O ∈ orthMat n, μ.map (act O) = μ := fun O hO => by
    rw [hμdef, ← map_act_eq hX O]; exact hinv O hO
  have hμsph := ae_map_unitSphere hX hXs
  have hUm := hU.aemeasurable
  have hUlaw : P.map U = unifSphere n := hU.map_eq
  have hφX := phi_eq_charFun P hX
  have hφU := phi_eq_charFun P hUm
  rw [hUlaw] at hφU
  have hradμ : ∀ s t : Rn n, ‖s‖ = ‖t‖ → charFun μ s = charFun μ t :=
    fun s t h => charFun_radial (orthMat n) subset_rfl
      (fun u v hu hv => orthMat_transitive hu hv) hμinv h
  have hradσ : ∀ s t : Rn n, ‖s‖ = ‖t‖ → charFun (unifSphere n) s = charFun (unifSphere n) t :=
    fun s t h => charFun_radial (orthMat n) subset_rfl
      (fun u v hu hv => orthMat_transitive hu hv) (fun O hO => unifSphere_map_act n hO) h
  have hlaw : μ = unifSphere n := eq_unifSphere_of_invariant (orthMat n) subset_rfl
    (fun u v hu hv => orthMat_transitive hu hv) μ hμinv hμsph
  have hindep := integral_exp_inner_indep P hUm hX hUX
  rw [hUlaw] at hindep
  refine ⟨?_, ?_, ?_, ?_, ?_, hlaw⟩
  · intro O hO t
    rw [hφX, charFun_act (transpose_mem_orthMat hO) (hμinv _ (transpose_mem_orthMat hO))]
  · intro t
    rw [hφX]; exact hradμ _ _ (norm_smul_e₁ n t).symm
  · intro r _
    have h1 : ∫ ω, Complex.exp (((r * inner ℝ (U ω) (X ω) : ℝ) : ℂ) * Complex.I) ∂P =
        ∫ u, phi P X (r • u) ∂unifSphere n := by
      rw [hindep, integral_expInner_fst, hφX]
    have h2 : ∫ u, phi P X (r • u) ∂unifSphere n = phi P X (r • e₁ n) := by
      rw [hφX]; exact integral_charFun_sphere μ _ hradμ (unifSphere_ae_mem n) (e₁_mem n) r
    have h3 : ∀ x ∈ unitSphere n,
        ∫ ω, Complex.exp (((r * inner ℝ (U ω) x : ℝ) : ℂ) * Complex.I) ∂P =
          ∫ ω, Complex.exp (((r * inner ℝ (U ω) (e₁ n) : ℝ) : ℂ) * Complex.I) ∂P := by
      intro x hx
      rw [integral_exp_inner_fixed P hUm, integral_exp_inner_fixed P hUm, hUlaw]
      apply hradσ
      rw [norm_smul, norm_smul, show ‖x‖ = 1 from hx, show ‖e₁ n‖ = 1 from e₁_mem n]
    have h4 : ∫ ω, Complex.exp (((r * inner ℝ (U ω) (e₁ n) : ℝ) : ℂ) * Complex.I) ∂P =
        phi P U (r • e₁ n) := by
      rw [integral_exp_inner_fixed P hUm, hUlaw, hφU]
    have h5 : ∫ ω, Complex.exp (((r * inner ℝ (U ω) (X ω) : ℝ) : ℂ) * Complex.I) ∂P =
        phi P U (r • e₁ n) := by
      rw [hindep, integral_expInner_snd, hφU]
      exact integral_charFun_sphere _ μ hradσ hμsph (e₁_mem n) r
    exact ⟨h1, h2, h3, h4, h5, by rw [← h2, ← h1, h5]⟩
  · intro t
    rw [hφU]; exact hradσ _ _ (norm_smul_e₁ n t).symm
  · rw [hφX, hφU]; exact congrArg charFun hlaw

/-- **Q3 conclusion (l. 165).** A random vector carried by `𝕊^{n-1}` whose law is
`𝕆_n`-invariant has law `σ_{n-1}`. -/
theorem sphere_law_of_orth_invariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} [NeZero n] (X : Ω → Rn n) (hX : AEMeasurable X P)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ unitSphere n)
    (hinv : ∀ O ∈ orthMat n, P.map (fun ω => act O (X ω)) = P.map X) :
    P.map X = unifSphere n :=
  eq_unifSphere_of_invariant (orthMat n) subset_rfl
    (fun u v hu hv => orthMat_transitive hu hv) (P.map X)
    (fun O hO => by rw [← map_act_eq hX O]; exact hinv O hO) (ae_map_unitSphere hX hXs)

/-- **Q5, `n ≥ 2` (l. 179–180, solution l. 538–542).** Invariance under `SO_n` alone suffices. -/
theorem sphere_law_of_specOrth_invariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) (X : Ω → Rn n) (hX : AEMeasurable X P)
    (hXs : ∀ᵐ ω ∂P, X ω ∈ unitSphere n)
    (hinv : ∀ O ∈ specOrthMat n, P.map (fun ω => act O (X ω)) = P.map X) :
    P.map X = unifSphere n := by
  have : NeZero n := ⟨by omega⟩
  exact eq_unifSphere_of_invariant (specOrthMat n) (fun O hO => hO.1)
    (fun u v hu hv => specOrthMat_transitive hn hu hv) (P.map X)
    (fun O hO => by rw [← map_act_eq hX O]; exact hinv O hO) (ae_map_unitSphere hX hXs)

/-! ### Dimension one -/

section DimOne

theorem act_dim_one (O : Matrix (Fin 1) (Fin 1) ℝ) (x : Rn 1) : act O x = O 0 0 • x := by
  ext i
  fin_cases i
  simp [act, Matrix.mulVec, dotProduct]

theorem eq_smul_e₁_dim_one (x : Rn 1) : x = x 0 • e₁ 1 := by
  ext i
  fin_cases i
  simp [e₁]

theorem orthMat_one_cases {O : Matrix (Fin 1) (Fin 1) ℝ} (hO : O ∈ orthMat 1) :
    O 0 0 = 1 ∨ O 0 0 = -1 := by
  have h : (O.transpose * O) 0 0 = 1 := by rw [show O.transpose * O = 1 from hO]; rfl
  simp [Matrix.mul_apply] at h
  exact mul_self_eq_one_iff.mp h

theorem eq_one_of_dim_one {O : Matrix (Fin 1) (Fin 1) ℝ} (h : O 0 0 = 1) : O = 1 := by
  ext i j; fin_cases i; fin_cases j; simpa using h

/-- `SO_1 = {1}` (l. 543). -/
theorem specOrthMat_one : specOrthMat 1 = {1} := by
  ext O
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hdet⟩
    rw [Matrix.det_fin_one] at hdet
    exact eq_one_of_dim_one hdet
  · rintro rfl; exact one_mem_specOrthMat 1

theorem neg_one_mem_orthMat_one : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ orthMat 1 := by
  simp [orthMat]

theorem e₁_ne_neg : e₁ 1 ≠ -e₁ 1 := by
  intro h
  have := congrArg (fun x : Rn 1 => x 0) h
  simp [e₁] at this
  norm_num at this

theorem norm_dim_one (x : Rn 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- `𝕊^0 = {-1, 1}` (l. 486, 543). -/
theorem unitSphere_one : unitSphere 1 = {e₁ 1, -e₁ 1} := by
  ext x
  simp only [unitSphere, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [norm_dim_one]
  constructor
  · intro h
    rcases abs_eq (zero_le_one' ℝ) |>.mp h with h1 | h1
    · left; rw [eq_smul_e₁_dim_one x, h1, one_smul]
    · right; rw [eq_smul_e₁_dim_one x, h1, neg_one_smul]
  · rintro (rfl | rfl) <;> simp [e₁]

/-- **Solution of Q2, `n = 1` (l. 485–487).** An element of `𝕆_1` permutes the two points of
`𝕊^0`. -/
theorem orthMat_one_permutes {O : Matrix (Fin 1) (Fin 1) ℝ} (hO : O ∈ orthMat 1) :
    (act O (e₁ 1) = e₁ 1 ∧ act O (-e₁ 1) = -e₁ 1) ∨
      (act O (e₁ 1) = -e₁ 1 ∧ act O (-e₁ 1) = e₁ 1) := by
  rcases orthMat_one_cases hO with h | h
  · left; simp [act_dim_one, h]
  · right; simp [act_dim_one, h]

/-- The two-point law `p δ_1 + (1-p) δ_{-1}` on `𝕊^0`. -/
def twoPoint (p : ℝ) : Measure (Rn 1) :=
  ENNReal.ofReal p • Measure.dirac (e₁ 1) + ENNReal.ofReal (1 - p) • Measure.dirac (-e₁ 1)

theorem twoPoint_isProbability {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (twoPoint p) := by
  constructor
  simp only [twoPoint, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (by linarith)]
  simp

theorem twoPoint_apply_e₁ (p : ℝ) : twoPoint p {e₁ 1} = ENNReal.ofReal p := by
  simp [twoPoint, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), e₁_ne_neg.symm]

theorem twoPoint_ae_mem (p : ℝ) : ∀ᵐ x ∂twoPoint p, x ∈ unitSphere 1 := by
  rw [twoPoint, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (measurableSet_unitSphere 1)).2 (by simp [e₁])
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (measurableSet_unitSphere 1)).2 (by simp [e₁])

theorem twoPoint_map_act (p : ℝ) (O : Matrix (Fin 1) (Fin 1) ℝ) :
    (twoPoint p).map (act O) = ENNReal.ofReal p • Measure.dirac (act O (e₁ 1)) +
      ENNReal.ofReal (1 - p) • Measure.dirac (act O (-e₁ 1)) := by
  rw [twoPoint, Measure.map_add _ _ (measurable_act O), Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' (measurable_act O), Measure.map_dirac' (measurable_act O)]
  all_goals exact (measurable_act O).aemeasurable

theorem twoPoint_half_orth_invariant {O : Matrix (Fin 1) (Fin 1) ℝ} (hO : O ∈ orthMat 1) :
    (twoPoint (1 / 2)).map (act O) = twoPoint (1 / 2) := by
  rw [twoPoint_map_act]
  rcases orthMat_one_permutes hO with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2, twoPoint, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, add_comm]

/-- **`σ_0 = (δ_{-1} + δ_1)/2` (l. 149).** -/
theorem unifSphere_one_eq : unifSphere 1 = (1 / 2 : ℝ≥0∞) • (Measure.dirac (-e₁ 1) + Measure.dirac (e₁ 1)) := by
  have := twoPoint_isProbability (p := 1 / 2) (by norm_num) (by norm_num)
  have h := eq_unifSphere_of_invariant (orthMat 1) subset_rfl
    (fun u v hu hv => orthMat_transitive hu hv) (twoPoint (1 / 2))
    (fun O hO => twoPoint_half_orth_invariant hO) (twoPoint_ae_mem _)
  rw [← h, twoPoint, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add, add_comm]
  congr 2 <;> simp

theorem unifSphere_one_apply_e₁ : unifSphere 1 {e₁ 1} = 1 / 2 := by
  rw [unifSphere_one_eq]
  simp [add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _), e₁_ne_neg.symm]

theorem twoPoint_eq_unif_iff {p : ℝ} (hp0 : 0 ≤ p) :
    twoPoint p = unifSphere 1 ↔ p = 1 / 2 := by
  constructor
  · intro h
    have := twoPoint_apply_e₁ p
    rw [h, unifSphere_one_apply_e₁] at this
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp] at this
    exact ((ENNReal.ofReal_eq_ofReal_iff (by norm_num) hp0).mp this).symm
  · rintro rfl
    have := twoPoint_isProbability (p := 1 / 2) (by norm_num) (by norm_num)
    exact eq_unifSphere_of_invariant (orthMat 1) subset_rfl
      (fun u v hu hv => orthMat_transitive hu hv) (twoPoint (1 / 2))
      (fun O hO => twoPoint_half_orth_invariant hO) (twoPoint_ae_mem _)

/-- **Q5, `n = 1` (l. 179–180, solution l. 542–545).** `SO_1 = {1}`, `𝕊^0 = {-1, 1}`; every
two-point law `p δ_1 + (1-p) δ_{-1}`, `p ∈ [0,1]`, is a probability carried by `𝕊^0` and is
`SO_1`-invariant; it equals `σ_0` iff `p = 1/2`, and it is `𝕆_1`-invariant iff `p = 1/2`.
In particular `SO_1`-invariance does not characterize `σ_0`. -/
theorem dim_one_rotation_answer :
    specOrthMat 1 = {1} ∧ unitSphere 1 = {e₁ 1, -e₁ 1} ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      IsProbabilityMeasure (twoPoint p) ∧ (∀ᵐ x ∂twoPoint p, x ∈ unitSphere 1) ∧
      (∀ O ∈ specOrthMat 1, (twoPoint p).map (act O) = twoPoint p) ∧
      (twoPoint p = unifSphere 1 ↔ p = 1 / 2) ∧
      ((∀ O ∈ orthMat 1, (twoPoint p).map (act O) = twoPoint p) ↔ p = 1 / 2)) ∧
    ¬ (∀ μ : Measure (Rn 1), IsProbabilityMeasure μ → (∀ᵐ x ∂μ, x ∈ unitSphere 1) →
      (∀ O ∈ specOrthMat 1, μ.map (act O) = μ) → μ = unifSphere 1) := by
  have hSO : ∀ p, ∀ O ∈ specOrthMat 1, (twoPoint p).map (act O) = twoPoint p := by
    intro p O hO
    rw [specOrthMat_one] at hO
    rw [Set.mem_singleton_iff.mp hO, show act (1 : Matrix (Fin 1) (Fin 1) ℝ) = id from
      funext act_one, Measure.map_id]
  refine ⟨specOrthMat_one, unitSphere_one, ?_, ?_⟩
  · intro p hp0 hp1
    refine ⟨twoPoint_isProbability hp0 hp1, twoPoint_ae_mem p, hSO p, twoPoint_eq_unif_iff hp0,
      ?_⟩
    constructor
    · intro h
      have hm := h (-1) neg_one_mem_orthMat_one
      have hv := congrArg (fun μ : Measure (Rn 1) => μ {e₁ 1}) hm
      rw [twoPoint_map_act, twoPoint_apply_e₁] at hv
      simp [act_dim_one, add_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _),
        e₁_ne_neg.symm] at hv
      have := (ENNReal.ofReal_eq_ofReal_iff (by linarith) hp0).mp hv
      linarith
    · rintro rfl O hO
      exact twoPoint_half_orth_invariant hO
  · intro h
    have := twoPoint_isProbability (p := 1) (by norm_num) (by norm_num)
    have := (twoPoint_eq_unif_iff (p := 1) (by norm_num)).mp
      (h _ inferInstance (twoPoint_ae_mem 1) (hSO 1))
    norm_num at this

end DimOne

/-! ### Complements to Q1 (solution l. 475–484) -/

theorem abs_det_of_mem_orthMat {n : ℕ} {O : Matrix (Fin n) (Fin n) ℝ} (hO : O ∈ orthMat n) :
    |O.det| = 1 := by
  have h := congrArg Matrix.det (show O.transpose * O = 1 from hO)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have : |O.det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  nlinarith [abs_nonneg O.det, sq_nonneg (|O.det| - 1)]

theorem gaussianIsotropicDensity_eq {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (z : Rn n) :
    ProSto.Gaussian.gaussianIsotropicDensity n σ z =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2)) := by
  have ha : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [ProSto.Gaussian.gaussianIsotropicDensity, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ha.le,
    div_eq_mul_inv, mul_comm, neg_div]
  rw [show (-(n : ℝ) / 2) = -(1 / 2 * (n : ℝ)) by ring, Real.rpow_neg ha.le]

/-- **Solution of Q1, l. 475–479.** `Z ∼ N(0, σ² I_n)`, `σ > 0`, has density
`p(z) = (2πσ²)^{-n/2} exp(-‖z‖²/(2σ²))`; for `O ∈ 𝕆_n` the change of variables `z = Oᵀ y`
has a Jacobian of absolute value `1` and preserves the norm (so `p(Oᵀ y) = p(y)`), and `OZ`
has density `p`. -/
theorem gaussian_density_change_of_variables {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Z : Ω → Rn n) (σ : ℝ) (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    (∀ z, ProSto.Gaussian.gaussianIsotropicDensity n σ z =
      (2 * Real.pi * σ ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * σ ^ 2))) ∧
    P.map Z = volume.withDensity
      (fun z => ENNReal.ofReal (ProSto.Gaussian.gaussianIsotropicDensity n σ z)) ∧
    ∀ O ∈ orthMat n, |O.det| = 1 ∧ (∀ y, ‖act O.transpose y‖ = ‖y‖) ∧
      (∀ y, ProSto.Gaussian.gaussianIsotropicDensity n σ (act O.transpose y) =
        ProSto.Gaussian.gaussianIsotropicDensity n σ y) ∧
      P.map (fun ω => act O (Z ω)) = volume.withDensity
        (fun z => ENNReal.ofReal (ProSto.Gaussian.gaussianIsotropicDensity n σ z)) := by
  have hfs := ProSto.Gaussian.gaussianIsotropic_full_source P Z 0 _ (isoCov_posSemidef n σ) hZ
  have hden : P.map Z = volume.withDensity
      (fun z => ENNReal.ofReal (ProSto.Gaussian.gaussianIsotropicDensity n σ z)) := by
    rw [hZ.map_eq]; exact hfs.2.1 σ hσ
  refine ⟨fun z => gaussianIsotropicDensity_eq hσ z, hden, fun O hO => ⟨abs_det_of_mem_orthMat hO,
    fun y => norm_act (transpose_mem_orthMat hO) y, fun y => ?_, ?_⟩⟩
  · simp only [ProSto.Gaussian.gaussianIsotropicDensity, norm_act (transpose_mem_orthMat hO)]
  · rw [← hden]; exact (hfs.2.2.1.mpr ⟨rfl, σ, hσ.le, rfl⟩) (isoOf O hO)

/-- **Solution of Q1, `n = 1` (l. 482–483).** The sign `Z/|Z|` of `Z ∼ N(0, σ²)` is uniform on
`{-1, 1}` and independent of `|Z|`. -/
theorem gaussian_dim_one_sign {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → Rn 1) (σ : ℝ) (hσ : 0 < σ)
    (hZ : HasLaw Z (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P) :
    (∀ ω, ‖Z ω‖ = |Z ω 0|) ∧
    P.map (fun ω => ‖Z ω‖⁻¹ • Z ω) =
      (1 / 2 : ℝ≥0∞) • (Measure.dirac (-e₁ 1) + Measure.dirac (e₁ 1)) ∧
    IndepFun (fun ω => ‖Z ω‖) (fun ω => ‖Z ω‖⁻¹ • Z ω) P := by
  obtain ⟨-, -, hI, -, hL⟩ := gaussian_isotropic_sphere P Z σ hσ hZ
  exact ⟨fun ω => norm_dim_one (Z ω), hL.trans unifSphere_one_eq, hI⟩

/-- **Solution of Q1, `σ = 0` (l. 483–484).** `Z ∼ δ_0`, the law is still `𝕆_n`-invariant, but
`Z = 0` a.s. so the direction `Z/‖Z‖` is not defined (its formal value `0⁻¹ • 0 = 0` is not on
the sphere). -/
theorem gaussian_zero_variance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (Z : Ω → Rn n)
    (hZ : HasLaw Z (multivariateGaussian 0 ((0 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) P) :
    P.map Z = Measure.dirac 0 ∧
    (∀ O ∈ orthMat n, P.map (fun ω => act O (Z ω)) = P.map Z) ∧
    ∀ᵐ ω ∂P, Z ω = 0 ∧ ‖Z ω‖⁻¹ • Z ω ∉ unitSphere n := by
  have hfs := ProSto.Gaussian.gaussianIsotropic_full_source P Z 0 _ (isoCov_posSemidef n 0) hZ
  have hd : P.map Z = Measure.dirac 0 := (hfs.2.2.2 0 le_rfl rfl rfl).2.2 rfl
  refine ⟨hd, fun O hO => (hfs.2.2.1.mpr ⟨rfl, 0, le_rfl, rfl⟩) (isoOf O hO), ?_⟩
  have h0 : ∀ᵐ x ∂(P.map Z), x = 0 := by
    rw [hd]; exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  filter_upwards [(ae_map_iff hZ.aemeasurable (measurableSet_singleton 0)).1 h0] with ω hω
  refine ⟨hω, ?_⟩
  rw [hω]; simp [unitSphere]

/-! ### The polar formula (l. 145–149) -/

theorem sphereArea_eq (n : ℕ) : sphereArea n = n * volume (Metric.ball (0 : Rn n) 1) := by
  rw [sphereArea, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

theorem sphereArea_pos (n : ℕ) [NeZero n] : sphereArea n ≠ 0 := by
  rw [sphereArea_eq]
  exact mul_ne_zero (by exact_mod_cast NeZero.ne n) (measure_ball_pos _ _ one_pos).ne'

theorem sphereArea_lt_top (n : ℕ) : sphereArea n ≠ ⊤ := by
  rw [sphereArea_eq]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) measure_ball_lt_top.ne

/-- `|𝕊^0| = 2` (l. 520–521). -/
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq, InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]
  simp

/-- **Polar formula, l. 145–149.** `dx = |𝕊^{n-1}| r^{n-1} dr dσ_{n-1}(θ)`: for every measurable
`F ≥ 0` on `ℝ^n` (`n ≥ 1`),
`∫ F dx = |𝕊^{n-1}| ∫_0^∞ r^{n-1} (∫ F(rθ) dσ_{n-1}(θ)) dr`. -/
theorem polar_formula (n : ℕ) [NeZero n] (F : Rn n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x, F x ∂volume = sphereArea n *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * ∫⁻ θ, F (r • θ) ∂unifSphere n := by
  let G : sphere (0 : Rn n) 1 × Ioi (0 : ℝ) → ℝ≥0∞ := fun p => F ((p.2 : ℝ) • (p.1 : Rn n))
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hS : ∀ r : ℝ, (∫⁻ θ : sphere (0 : Rn n) 1, F (r • (θ : Rn n)) ∂(volume : Measure (Rn n)).toSphere)
      = sphereArea n * ∫⁻ θ, F (r • θ) ∂unifSphere n := by
    intro r
    have hm : Measurable (fun θ : Rn n => F (r • θ)) := by fun_prop
    rw [unifSphere, ProSto.Gaussian.sphereGaussianUnitSurfaceLaw, lintegral_smul_measure,
      lintegral_map hm measurable_subtypeVal, smul_eq_mul, ← mul_assoc, ← sphereArea,
      ENNReal.mul_inv_cancel (sphereArea_pos n) (sphereArea_lt_top n), one_mul]
  calc ∫⁻ x, F x ∂volume
      = ∫⁻ x : ({0}ᶜ : Set (Rn n)), F x ∂((volume : Measure (Rn n)).comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton (0 : Rn n)).compl F]
        rw [Measure.restrict_eq_self_of_ae_mem (by simp [ae_iff])]
    _ = ∫⁻ p, G p ∂((volume : Measure (Rn n)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Rn n) - 1))) := by
        rw [← (volume : Measure (Rn n)).measurePreserving_homeomorphUnitSphereProd.lintegral_comp hG]
        apply lintegral_congr
        intro x
        simp only [G, homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr x.2), one_smul]
    _ = ∫⁻ r, ∫⁻ θ, G (θ, r) ∂(volume : Measure (Rn n)).toSphere
          ∂(Measure.volumeIoiPow (Module.finrank ℝ (Rn n) - 1)) :=
        lintegral_prod_symm _ hG.aemeasurable
    _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ (n - 1)) *
          (sphereArea n * ∫⁻ θ, F ((r : ℝ) • θ) ∂unifSphere n)
          ∂((volume : Measure ℝ).comap (↑)) := by
        rw [Measure.volumeIoiPow, finrank_euclideanSpace_fin,
          lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop)]
        · apply lintegral_congr; intro r
          simp only [Pi.mul_apply, G]
          rw [hS]
        · exact hG.lintegral_prod_left'.aemeasurable
    _ = _ := by
        rw [lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * (sphereArea n * ∫⁻ θ, F (r • θ) ∂unifSphere n)),
          ← lintegral_const_mul' _ _ (sphereArea_lt_top n)]
        apply lintegral_congr; intro r
        ring
