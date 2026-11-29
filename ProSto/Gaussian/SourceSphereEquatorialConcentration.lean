import ProSto.Gaussian.SphereGaussianSurfaceSupport
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Equatorial concentration for normalized uniform surface measure. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace ProSto.Gaussian

private theorem surface_invariant {n : ℕ} [NeZero n]
    (R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))).map R =
      sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n)) := by
  rw [← sphereGaussian_standard_direction_law n,
    Measure.map_map R.continuous.measurable sphereGaussianDirection_measurable]
  have he : (R ∘ sphereGaussianDirection) = sphereGaussianDirection ∘ R := by
    funext x
    simp [sphereGaussianDirection]
  rw [he,←Measure.map_map sphereGaussianDirection_measurable R.continuous.measurable,stdGaussian_map R]

private theorem surface_second_moment {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖=1) :
    let μ := sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))
    (∫ x, (inner ℝ u x)^2 ∂μ) = 1 / n := by
  let μ := sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))
  let : IsProbabilityMeasure μ := by dsimp [μ]; rw [← sphereGaussian_standard_direction_law n]; infer_instance
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hval (i : Fin n) :
      (∫ x : EuclideanSpace ℝ (Fin n), (x i)^2 ∂μ) = ∫ x, (inner ℝ u x)^2 ∂μ := by
    let R := Submodule.reflection (ℝ ∙ (u - b i))ᗮ
    have he : R u = b i := Submodule.reflection_sub (hu.trans (b.norm_eq_one i).symm)
    have hpoint (x : EuclideanSpace ℝ (Fin n)) : (R x) i = inner ℝ u x := by
      calc
        _ = inner ℝ (b i) (R x) := by simp [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
        _ = inner ℝ (R u) (R x) := by rw [he]
        _ = _ := R.inner_map_map u x
    have hh := integral_map (μ := μ) R.continuous.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) => (x i)^2) (μ.map R) by fun_prop)
    rw [surface_invariant R] at hh
    simpa only [hpoint] using hh
  have hi (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) => (x i)^2) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards [sphereGaussian_unit_surface_norm_ae] with x hx
    have hh := abs_real_inner_le_norm (b i) x
    have hc : |x i| ≤ 1 := by
      simpa [b,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,hx] using hh
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hsum : (∑ i : Fin n, ∫ x : EuclideanSpace ℝ (Fin n), (x i)^2 ∂μ) = 1 := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    have h1 : (fun x : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n, (x i)^2) =ᵐ[μ] fun _ => (1:ℝ) := by
      filter_upwards [sphereGaussian_unit_surface_norm_ae] with x hx
      rw [← EuclideanSpace.real_norm_sq_eq,hx,one_pow]
    rw [integral_congr_ae h1]; simp
  simp only [hval,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact (eq_div_iff (by exact_mod_cast NeZero.ne n : (n : ℝ) ≠ 0)).mpr (by linarith)

/-- For each equatorial hyperplane, the uniform probability of lying at
normal distance at least ε is bounded by 1/(n ε²), uniformly in its normal. -/
theorem source_sphere_equatorial_concentration {n : ℕ} [NeZero n] (u : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖=1) (ε : ℝ) (hε : 0 < ε) :
    let μ := sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))
    (∫ x, (inner ℝ u x)^2 ∂μ) = 1/n ∧
      μ.real {x | ε ≤ |inner ℝ u x|} ≤ 1 / ((n:ℝ)*ε^2) := by
  let μ := sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin n))
  let : IsProbabilityMeasure μ := by dsimp [μ]; rw [← sphereGaussian_standard_direction_law n]; infer_instance
  have hm := surface_second_moment u hu
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin n) => (inner ℝ u x)^2) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [sphereGaussian_unit_surface_norm_ae] with x hx
    have h := abs_real_inner_le_norm u x
    rw [hu,hx,one_mul] at h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (inner ℝ u x),abs_nonneg (inner ℝ u x)]
  have hb := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun x => (inner ℝ u x)^2)
    (ae_of_all _ fun x => sq_nonneg _) hi (ε^2)
  have he : {x : EuclideanSpace ℝ (Fin n) | ε^2 ≤ (inner ℝ u x)^2} = {x | ε ≤ |inner ℝ u x|} := by
    ext x
    change (ε^2 ≤ (inner ℝ u x)^2) ↔ ε ≤ |inner ℝ u x|
    exact (by simpa only [sq_abs] using (sq_le_sq₀ hε.le (abs_nonneg (inner ℝ u x))))
  rw [he,hm] at hb
  refine ⟨hm,?_⟩
  rw [← div_div]
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by linarith)
/-- A narrow slab through the origin lies in a small extrinsic neighborhood
of the actual unit equatorial subsphere. -/
private theorem close_equator {n : ℕ} (x u : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hu : ‖u‖ = 1)
    (ha : |inner ℝ u x| < 1) :
    ∃ y, ‖y‖ = 1 ∧ inner ℝ u y = 0 ∧ dist x y ≤ 2 * |inner ℝ u x| := by
  let a := inner ℝ u x
  let q := x - a • u
  have hdist : ‖x-q‖ = |a| := by simp [q,norm_smul,hu,Real.norm_eq_abs]
  have hq : q ≠ 0 := by
    intro h
    rw [h,sub_zero,hx] at hdist
    exact ha.ne' hdist
  let y := ‖q‖⁻¹ • q
  have hor : inner ℝ u q = 0 := by
    simp [q,inner_sub_right,real_inner_smul_right,hu,a]
  have hy : ‖y‖ = 1 := by simp [y,norm_smul,hq]
  have he : q = ‖q‖ • y := by simp [y,smul_smul,hq]
  have hd : dist q y ≤ |a| := by
    calc
      dist q y = ‖‖q‖ • y - (1:ℝ) • y‖ := by rw [← he,one_smul,dist_eq_norm]
      _ = |‖q‖-1| := by rw [← sub_smul,norm_smul,hy,mul_one,Real.norm_eq_abs]
      _ = |‖q‖-‖x‖| := by rw [hx]
      _ ≤ ‖x-q‖ := by simpa only [dist_eq_norm,Real.norm_eq_abs,norm_sub_rev q x] using dist_norm_norm_le q x
      _ = _ := hdist
  refine ⟨y,hy,by simp [y,real_inner_smul_right,hor],?_⟩
  calc
    dist x y ≤ dist x q + dist q y := dist_triangle _ _ _
    _ ≤ 2*|a| := by rw [dist_eq_norm x q,hdist]; linarith

/-- For any fixed ambient distance and any sequence of oriented equators,
the mass outside that neighborhood tends to zero as dimension increases. -/
theorem source_sphere_equatorial_neighborhood_limit
    (u : (n : ℕ) → EuclideanSpace ℝ (Fin (n+1))) (hu : ∀ n, ‖u n‖ = 1)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin (n+1)))).real
      {x | ∀ y, ‖y‖ = 1 → inner ℝ (u n) y = 0 → ε ≤ dist x y}) atTop (𝓝 0) := by
  let δ := min 1 (ε/2)
  have hδ : 0 < δ := lt_min one_pos (half_pos hε)
  have hb (n : ℕ) :
      (sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin (n+1)))).real
        {x | ∀ y, ‖y‖ = 1 → inner ℝ (u n) y = 0 → ε ≤ dist x y} ≤
        1 / (((n:ℝ)+1)*δ^2) := by
    let μ := sphereGaussianUnitSurfaceLaw (EuclideanSpace ℝ (Fin (n+1)))
    let : IsProbabilityMeasure μ := by dsimp [μ]; rw [←sphereGaussian_standard_direction_law (n+1)]; infer_instance
    have hle : {x | ∀ y, ‖y‖ = 1 → inner ℝ (u n) y = 0 → ε ≤ dist x y} ≤ᵐ[μ]
        {x | δ ≤ |inner ℝ (u n) x|} := by
      filter_upwards [sphereGaussian_unit_surface_norm_ae] with x hx hfar
      by_contra! h
      have ha : |inner ℝ (u n) x| < δ := h
      obtain ⟨y,hy,hor,hd⟩ := close_equator x (u n) hx (hu n) (ha.trans_le (min_le_left _ _))
      have hf := hfar y hy hor
      linarith [ha.trans_le (min_le_right 1 (ε/2))]
    have hbound := (source_sphere_equatorial_concentration (u n) (hu n) δ hδ).2
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hle)).trans (by simpa [μ,measureReal_def] using hbound)
  apply squeeze_zero (fun _ => measureReal_nonneg) hb
  apply tendsto_const_nhds.div_atTop
  exact (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).atTop_mul_const (sq_pos_of_pos hδ)

end ProSto.Gaussian
