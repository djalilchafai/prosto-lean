import ProSto.Gaussian.CramerGaussianEntireLogarithm

/-! A quadratic exponential growth bound derived from the Gaussian sum. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cramerGaussian_exp_mean_le_mgf
    (hX : Integrable X P) (t : ℝ)
    (ht : Integrable (fun ω ↦ Real.exp (t * X ω)) P) :
    Real.exp (t * ∫ ω, X ω ∂P) ≤ mgf X P t := by
  let m := ∫ ω, X ω ∂P
  have hlin : Integrable (fun ω ↦ 1 + t * (X ω - m)) P :=
    (integrable_const 1).add ((hX.sub (integrable_const m)).const_mul t)
  have hpoint (ω : Ω) :
      Real.exp (t * m) * (1 + t * (X ω - m)) ≤ Real.exp (t * X ω) := by
    calc
      _ ≤ Real.exp (t * m) * Real.exp (t * (X ω - m)) := by
        gcongr
        simpa [add_comm] using Real.add_one_le_exp (t * (X ω - m))
      _ = Real.exp (t * X ω) := by rw [← Real.exp_add]; congr 1 <;> ring
  have hi := integral_mono (hlin.const_mul (Real.exp (t * m))) ht hpoint
  have hm : (∫ ω, Real.exp (t * m) * (1 + t * (X ω - m)) ∂P) =
      Real.exp (t * m) := by
    have hsub : Integrable (fun ω ↦ X ω - m) P := hX.sub (integrable_const m)
    rw [integral_const_mul, integral_add (integrable_const 1)
      (hsub.const_mul t), integral_const_mul,
      integral_sub hX (integrable_const m)]
    simp [m]
  simpa only [hm, mgf] using hi

theorem cramerGaussian_left_mgf_upper_bound
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (t : ℝ) :
    mgf X P t ≤ Real.exp ((∫ ω, X ω ∂P) * t +
      (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * t ^ 2 / 2) := by
  obtain ⟨hL, hR⟩ := cramerGaussian_summands_memLp hX hY hXY hS 1
  have hXL := memLp_one_iff_integrable.mp hL
  have hYR := memLp_one_iff_integrable.mp hR
  have hEX := cramerGaussian_left_integrable_exp hX hY hXY hS t
  have hEY := cramerGaussian_right_integrable_exp hX hY hXY hS t
  have hlow := cramerGaussian_exp_mean_le_mgf hYR t hEY
  have hpos := (mgf_pos hEX).le
  have hprod : mgf X P t * mgf Y P t =
      Real.exp ((∫ ω, X ω + Y ω ∂P) * t +
        (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * t ^ 2 / 2) := by
    rw [← hXY.mgf_add hEX.aestronglyMeasurable hEY.aestronglyMeasurable]
    exact mgf_gaussianReal (cramerGaussian_sum_hasLaw hS) t
  have hle := mul_le_mul_of_nonneg_left hlow hpos
  rw [hprod, integral_add hXL hYR] at hle
  have heq : Real.exp (((∫ ω, X ω ∂P) + ∫ ω, Y ω ∂P) * t +
        (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * t ^ 2 / 2) =
      Real.exp ((∫ ω, X ω ∂P) * t +
        (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * t ^ 2 / 2) *
        Real.exp (t * ∫ ω, Y ω ∂P) := by
    rw [← Real.exp_add]
    congr 1 <;> ring
  rw [heq] at hle
  exact (mul_le_mul_iff_left₀ (Real.exp_pos _)).mp hle

theorem cramerGaussian_left_complexMGF_upper_bound
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) (z : ℂ) :
    ‖complexMGF X P z‖ ≤ Real.exp ((∫ ω, X ω ∂P) * z.re +
      (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * z.re ^ 2 / 2) :=
  norm_complexMGF_le_mgf.trans (cramerGaussian_left_mgf_upper_bound hX hY hXY hS z.re)

theorem cramerGaussian_left_logarithm_re_bound
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P)
    {g : ℂ → ℂ} (hg : ∀ z, Complex.exp (g z) = complexMGF X P z) (z : ℂ) :
    (g z).re ≤ (∫ ω, X ω ∂P) * z.re +
      (Var[fun ω ↦ X ω + Y ω; P]).toNNReal * z.re ^ 2 / 2 := by
  apply Real.exp_le_exp.mp
  rw [← Complex.norm_exp, hg]
  exact cramerGaussian_left_complexMGF_upper_bound hX hY hXY hS z

end ProSto.Gaussian
