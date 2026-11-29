import ProSto.Gaussian.HeatSourceDensity
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Complex.RealDeriv

/-! The Gaussian Fourier heat multiplier in `ch-gaussiennes.tex` lines
510–513. Angular frequency θ corresponds to θ/(2π) in Mathlib. -/

open MeasureTheory ProbabilityTheory FourierTransform
open scoped NNReal ENNReal SchwartzMap Laplacian Topology
noncomputable section
namespace ProSto.Gaussian

/-- The chapter uses angular frequency in the Fourier transform. -/
def heatAngularFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℂ := 𝓕 f ((2 * Real.pi)⁻¹ • θ)

private theorem angular_integral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    heatAngularFourier f θ = ∫ z, Complex.exp (-(inner ℝ z θ : ℝ) * Complex.I) * f z := by
  rw [heatAngularFourier, Real.fourier_eq']
  apply integral_congr_ae
  exact .of_forall fun z => by
    dsimp only
    rw [real_inner_smul_right, smul_eq_mul]
    congr 2
    push_cast
    field_simp

/-- At each positive time the Fourier transform of the actual heat density
is the printed exponential, in the chapter's frequency convention. -/
theorem heat_density_angular_fourier {n : ℕ} (t : ℝ) (ht : 0 < t) (θ : EuclideanSpace ℝ (Fin n)) :
    heatAngularFourier (fun x => (sourceHeatKernel n t x : ℂ)) θ =
      (Real.exp (-(t / 2) * ‖θ‖ ^ 2) : ℂ) := by
  let s : ℝ≥0 := ⟨t, ht.le⟩
  have hpos (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ sourceHeatKernel n t x := by
    unfold sourceHeatKernel
    positivity
  have hm : Measurable (fun x => ENNReal.ofReal (sourceHeatKernel n t x)) := by
    unfold sourceHeatKernel
    fun_prop
  have hcf := sourceHeatLaw_charFun n s (-θ)
  rw [charFun_apply, sourceHeatLaw_density n s ht] at hcf
  rw [show (s : ℝ) = t from rfl] at hcf
  rw [integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hcf
  rw [angular_integral]
  simp only [inner_neg_right, Complex.ofReal_neg, ENNReal.toReal_ofReal (hpos _),
    Complex.real_smul, norm_neg] at hcf
  convert hcf using 1
  · apply integral_congr_ae
    exact .of_forall fun z => by
      dsimp only
      ring
  · rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring

/-- The Fourier transform of the heat density has the stated ordinary time
derivative at each positive time. -/
theorem heat_density_fourier_time_derivative {n : ℕ} (t : ℝ) (ht : 0 < t)
    (θ : EuclideanSpace ℝ (Fin n)) :
    let F := fun s : ℝ => heatAngularFourier (fun x => (sourceHeatKernel n s x : ℂ)) θ
    HasDerivAt F (-(‖θ‖ ^ 2 / 2 : ℝ) * F t) t := by
  dsimp only
  rw [heat_density_angular_fourier t ht]
  have hd : HasDerivAt (fun s : ℝ => -(s / 2) * ‖θ‖ ^ 2) (-(‖θ‖ ^ 2 / 2)) t := by
    convert (((hasDerivAt_id t).div_const 2).neg.mul_const (‖θ‖^2)) using 1
    · funext s; rfl
    · ring
  have he := hd.exp.ofReal_comp
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s : ℝ => (Real.exp (-(s/2) * ‖θ‖^2) : ℂ)) ?_ ?_
  · convert he using 1
    push_cast
    ring
  · exact (lt_mem_nhds ht).mono fun s hs => heat_density_angular_fourier s hs θ

/-- In angular frequency the Euclidean Laplacian acts by multiplication by
−‖θ‖² on Schwartz test functions. -/
theorem laplacian_angular_fourier {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (θ : EuclideanSpace ℝ (Fin n)) :
    heatAngularFourier (Δ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) θ = -(‖θ‖ ^ 2 : ℝ) * heatAngularFourier f θ := by
  let w := (2 * Real.pi)⁻¹ • θ
  change 𝓕 (⇑(Δ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))) w = _
  rw [← SchwartzMap.fourier_coe, SchwartzMap.laplacian_eq_fourierMultiplierCLM,
    FourierTransform.fourier_smul, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  change _ = -(‖θ‖ ^ 2 : ℝ) * 𝓕 (⇑f) w
  rw [← SchwartzMap.fourier_coe]
  simp only [Complex.real_smul, w, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2*Real.pi)⁻¹)]
  push_cast
  field_simp

end ProSto.Gaussian
