import ProSto.Gaussian.HeatBorelPrintedNormalization

/-! French ch-brownien.tex155–158: pointwise convolution of the printed real
Gaussian densities, proved by completing the square and translating the actual
normalized density. Strictly positive times, arbitrary finite dimension. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelPrintedKernel_completed_square (n : ℕ) (s t : ℝ)
    (hs : 0<s) (ht : 0<t) (x z : Fin n → ℝ) :
    heatBorelPrintedKernel n s (x-z)*heatBorelPrintedKernel n t z =
      heatBorelPrintedKernel n (s+t) x *
        heatBorelPrintedKernel n (s*t/(s+t)) (z-(t/(s+t))•x) := by
  have hsum : 0<s+t := add_pos hs ht
  have hv : 0<s*t/(s+t) := div_pos (mul_pos hs ht) hsum
  have hnormal : Real.sqrt (2*Real.pi*s)*Real.sqrt (2*Real.pi*t) =
      Real.sqrt (2*Real.pi*(s+t))*Real.sqrt (2*Real.pi*(s*t/(s+t))) := by
    rw [← Real.sqrt_mul (by positivity : 0≤2*Real.pi*s),
      ← Real.sqrt_mul (by positivity : 0≤2*Real.pi*(s+t))]
    congr 1
    field_simp
  have he (i : Fin n) :
      -(x i-z i)^2/(2*s) + -(z i)^2/(2*t) =
        -(x i)^2/(2*(s+t)) + -(z i-(t/(s+t))*x i)^2/(2*(s*t/(s+t))) := by
    field_simp
    ring
  have hexp : -(∑ i : Fin n, ((x-z) i)^2)/(2*s) + -(∑ i : Fin n, (z i)^2)/(2*t) =
      -(∑ i : Fin n, (x i)^2)/(2*(s+t)) +
        -(∑ i : Fin n, ((z-(t/(s+t))•x) i)^2)/(2*(s*t/(s+t))) := by
    have hh := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => he i)
    simpa only [Finset.sum_add_distrib,Finset.sum_div,Finset.sum_neg_distrib,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_div] using hh
  unfold heatBorelPrintedKernel
  rw [div_mul_div_comm,div_mul_div_comm,← Real.exp_add,← Real.exp_add,
    ← mul_pow,← mul_pow,hnormal,hexp]

theorem heatBorelPrintedKernel_convolution (n : ℕ) (s t : ℝ)
    (hs : 0<s) (ht : 0<t) (x : Fin n → ℝ) :
    (∫ z : Fin n → ℝ, heatBorelPrintedKernel n s (x-z)*heatBorelPrintedKernel n t z) =
      heatBorelPrintedKernel n (s+t) x := by
  have hv : 0<s*t/(s+t) := div_pos (mul_pos hs ht) (add_pos hs ht)
  simp_rw [heatBorelPrintedKernel_completed_square n s t hs ht x]
  rw [integral_const_mul]
  have hn : (∫ z : Fin n → ℝ, heatBorelPrintedKernel n (s*t/(s+t))
      (z-(t/(s+t))•x)) = 1 := by
    rw [integral_sub_right_eq_self]
    exact heatBorelPrintedKernel_integral_one n _ hv
  rw [hn,mul_one]

theorem heatBorelPrintedKernel_convolution_integrable (n : ℕ) (s t : ℝ)
    (hs : 0<s) (ht : 0<t) (x : Fin n → ℝ) :
    Integrable (fun z : Fin n → ℝ =>
      heatBorelPrintedKernel n s (x-z)*heatBorelPrintedKernel n t z) := by
  by_contra h
  have he := heatBorelPrintedKernel_convolution n s t hs ht x
  rw [integral_undef h] at he
  have hp : 0<heatBorelPrintedKernel n (s+t) x := by
    unfold heatBorelPrintedKernel
    positivity
  exact (ne_of_gt hp) he.symm

end ProSto.Gaussian
