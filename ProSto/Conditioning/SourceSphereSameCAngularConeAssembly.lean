import ProSto.Gaussian.SphereGaussianPolarIntegral
import ProSto.Conditioning.SourceSphereSameCChartJacobian
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
/-! Partial same-C spherical integration assembly. Ordinary product-space
three-dimensional substitution is proved; actual Euclidean toSphere cone
reduction is proved separately. Their angular-identity connection and all
conditioning limits remain outside this partial stage. -/
open MeasureTheory Metric Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning.SphereSameCAssembly
abbrev E := EuclideanSpace ℝ (Fin 3)
def radialGate (r : ℝ) : ℝ≥0∞ := if r<1 then 1 else 0
lemma radialGate_measurable : Measurable radialGate := by
  exact Measurable.ite measurableSet_Iio measurable_const measurable_const
lemma radialGate_integral :
    (∫⁻ r : Ioi (0:ℝ),radialGate r ∂Measure.volumeIoiPow 2)=(3:ℝ≥0∞)⁻¹ := by
  have he : (fun r : Ioi (0:ℝ) => radialGate r)=
      (Iio (⟨1,by norm_num⟩ : Ioi (0:ℝ))).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext r
    rfl
  rw [he,lintegral_indicator measurableSet_Iio]
  norm_num [Measure.volumeIoiPow_apply_Iio]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

/-- Exact bridge to the actual Mathlib surface measure, independent of
any angular chart or surface-area theorem. An angular chart is not assumed. -/
lemma actual_toSphere_lintegral_eq_three_mul_ball
    (H : E → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ s : sphere (0:E) 1,H s ∂(volume : Measure E).toSphere) =
      3*(∫⁻ x : E in ball 0 1,H (ProSto.Gaussian.sphereGaussianDirection x)) := by
  have hp := ProSto.Gaussian.sphereGaussian_polar_lintegral radialGate radialGate_measurable H hH
  have hd : Module.finrank ℝ E-1=2 := by simp [E]
  rw [hd,radialGate_integral] at hp
  have he : (fun x : E => H (ProSto.Gaussian.sphereGaussianDirection x)*radialGate ‖x‖)=
      (ball (0:E) 1).indicator (fun x => H (ProSto.Gaussian.sphereGaussianDirection x)) := by
    funext x
    by_cases hx : ‖x‖<1 <;> simp [radialGate,Set.indicator,Metric.mem_ball,dist_zero_right,hx]
  rw [he,lintegral_indicator measurableSet_ball] at hp
  symm
  rw [hp]
  calc
    3*((∫⁻ s : sphere (0:E) 1,H s ∂(volume : Measure E).toSphere)*(3:ℝ≥0∞)⁻¹) =
        (∫⁻ s : sphere (0:E) 1,H s ∂(volume : Measure E).toSphere)*(3*(3:ℝ≥0∞)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

lemma principal_cos_pos_iff (t : ℝ) (ht : t∈Ioo (-Real.pi) Real.pi) :
    0<Real.cos t ↔ t∈Ioo (-(Real.pi/2)) (Real.pi/2) := by
  constructor
  · intro hc
    constructor
    · by_contra hn
      have hn' : Real.pi/2≤-t := by linarith
      have hu : -t≤Real.pi+Real.pi/2 := by linarith [Real.pi_pos,ht.1]
      have hh := Real.cos_nonpos_of_pi_div_two_le_of_le hn' hu
      rw [Real.cos_neg] at hh
      linarith
    · by_contra hn
      have hn' : Real.pi/2≤t := by linarith
      have hu : t≤Real.pi+Real.pi/2 := by linarith [Real.pi_pos,ht.2]
      have hh := Real.cos_nonpos_of_pi_div_two_le_of_le hn' hu
      linarith
  · exact Real.cos_pos_of_mem_Ioo

/-- The second polar substitution needed by the angular calculation.
It is ordinary planar polar integration restricted to the right half-plane. -/
lemma halfPlane_polar_lintegral (G : ℝ×ℝ → ℝ≥0∞) :
    (∫⁻ q : ℝ×ℝ in {q | 0<q.1},G q) =
      ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
        ENNReal.ofReal p.1*G (polarCoord.symm p) := by
  let U : Set (ℝ×ℝ) := {q | 0<q.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_const measurable_fst
  let V : Set (ℝ×ℝ) := {p | 0<(polarCoord.symm p).1}
  have hV : MeasurableSet V :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_polarCoord_symm)).measurableSet
  have h := lintegral_comp_polarCoord_symm (U.indicator G)
  rw [lintegral_indicator hU] at h
  change (∫⁻ p in polarCoord.target,ENNReal.ofReal p.1*(U.indicator G) (polarCoord.symm p)) = _ at h
  have hfun : (fun p : ℝ×ℝ => ENNReal.ofReal p.1*(U.indicator G) (polarCoord.symm p)) =
      V.indicator (fun p => ENNReal.ofReal p.1*G (polarCoord.symm p)) := by
    funext p
    by_cases hp : 0<(polarCoord.symm p).1 <;> simp [U,V,Set.indicator,hp]
  rw [hfun,lintegral_indicator hV,Measure.restrict_restrict hV] at h
  have he : V∩polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    ext p
    constructor
    · intro hp
      have hr : 0<p.1 := hp.2.1
      have ht : p.2∈Ioo (-Real.pi) Real.pi := hp.2.2
      have hc : 0<Real.cos p.2 := by
        have hh : 0<p.1*Real.cos p.2 := hp.1
        exact (mul_pos_iff_of_pos_left hr).mp hh
      exact ⟨hr,(principal_cos_pos_iff p.2 ht).mp hc⟩
    · rintro ⟨hr,ht⟩
      refine ⟨?_,hr,?_⟩
      · change 0<p.1*Real.cos p.2
        exact mul_pos hr (Real.cos_pos_of_mem_Ioo ht)
      · constructor <;> linarith [Real.pi_pos,ht.1,ht.2]
  rw [he] at h
  exact h.symm


/-- Ordinary three-dimensional polar parametrization, with the vertical
coordinate last in the product representation ((x₀,x₂),x₁). -/
def sphericalProduct (r φ θ : ℝ) : (ℝ×ℝ)×ℝ :=
  ((r*Real.cos φ*Real.cos θ,r*Real.cos φ*Real.sin θ),r*Real.sin φ)

/-- First planar substitution and Tonelli, with the longitude outside. -/
theorem cylindrical_lintegral (F : (ℝ×ℝ)×ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : (ℝ×ℝ)×ℝ,F p) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,∫⁻ u in Ioi (0:ℝ),∫⁻ y : ℝ,
        ENNReal.ofReal u*F ((u*Real.cos θ,u*Real.sin θ),y) := by
  let Q : ℝ×ℝ → ℝ≥0∞ := fun q => ∫⁻ y : ℝ,F (q,y)
  have hQ : Measurable Q := hF.lintegral_prod_right'
  have hM : Measurable (fun p : (ℝ×ℝ)×ℝ =>
      ENNReal.ofReal p.1.1*F (polarCoord.symm p.1,p.2)) := by
    apply Measurable.mul
    · fun_prop
    · apply hF.comp
      fun_prop
  have hA : Measurable (fun p : ℝ×ℝ => ∫⁻ y : ℝ,
      ENNReal.ofReal p.1*F (polarCoord.symm p,y)) := hM.lintegral_prod_right'
  calc
    _ = ∫⁻ q : ℝ×ℝ,Q q := lintegral_prod F hF.aemeasurable
    _ = ∫⁻ p : ℝ×ℝ in polarCoord.target,ENNReal.ofReal p.1*Q (polarCoord.symm p) := by
      exact (lintegral_comp_polarCoord_symm Q).symm
    _ = ∫⁻ p : ℝ×ℝ in polarCoord.target,∫⁻ y : ℝ,
        ENNReal.ofReal p.1*F (polarCoord.symm p,y) := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      exact (lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))).symm
    _ = ∫⁻ u in Ioi (0:ℝ),∫⁻ θ in Ioo (-Real.pi) Real.pi,∫⁻ y : ℝ,
        ENNReal.ofReal u*F ((u*Real.cos θ,u*Real.sin θ),y) := by
      exact setLIntegral_prod _ hA.aemeasurable.restrict
    _ = _ := lintegral_lintegral_swap hA.aemeasurable


/-- The full-dimensional spherical product substitution is assembled from
two planar polar substitutions. No surface measure or area formula is used. -/
theorem sphericalProduct_lintegral (F : (ℝ×ℝ)×ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p : (ℝ×ℝ)×ℝ,F p) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (p.1^2*Real.cos p.2)*F (sphericalProduct p.1 p.2 θ) := by
  rw [cylindrical_lintegral F hF]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  let G : ℝ×ℝ → ℝ≥0∞ := fun q =>
    ENNReal.ofReal q.1*F ((q.1*Real.cos θ,q.1*Real.sin θ),q.2)
  have hG : Measurable G := by
    apply Measurable.mul
    · fun_prop
    · apply hF.comp
      fun_prop
  calc
    _ = ∫⁻ u in Ioi (0:ℝ),∫⁻ y : ℝ in Set.univ,G (u,y) := by simp only [Measure.restrict_univ]; rfl
    _ = ∫⁻ q : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Set.univ,G q :=
      (setLIntegral_prod G hG.aemeasurable).symm
    _ = ∫⁻ q : ℝ×ℝ in {q | 0<q.1},G q := by
      have hs : (Ioi (0:ℝ) ×ˢ (Set.univ : Set ℝ))={q : ℝ×ℝ | 0<q.1} := by ext q; simp
      rw [hs]
    _ = ∫⁻ p : ℝ×ℝ in Ioi (0:ℝ) ×ˢ Ioo (-(Real.pi/2)) (Real.pi/2),
        ENNReal.ofReal p.1*G (polarCoord.symm p) := halfPlane_polar_lintegral G
    _ = _ := by
      apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      intro p hp
      change ENNReal.ofReal p.1*(ENNReal.ofReal (p.1*Real.cos p.2)*
          F (sphericalProduct p.1 p.2 θ)) = _
      rw [← mul_assoc,← ENNReal.ofReal_mul hp.1.le,
        show p.1*(p.1*Real.cos p.2)=p.1^2*Real.cos p.2 by ring]

end ProSto.Conditioning.SphereSameCAssembly
