import ProSto.Brownian.ItoSourceElementaryCompactPaths
import ProSto.Brownian.WienerIntegralCompactStepLp

/-! Actual continuous Doob control for differences of elementary stochastic
integrals. This derives compact-path L2 Cauchy control from original-space
terminal L2 control; no uniform approximation contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
namespace ItoSourceDyadicElement
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem compactLp_difference_bound (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (a b : ItoSourceDyadicElement P F T) :
    ‖a.compactLp hB j-b.compactLp hB j‖ ≤ 2*‖a.integralLp hB j-b.integralLp hB j‖ := by
  let X : Ω → C(Icc (0 : ℝ≥0) T,ℝ) := a.compactPath hB j-b.compactPath hB j
  let M : ℝ≥0 → Ω → ℝ := a.process (B := B) j-b.process (B := B) j
  have hX : MemLp X 2 P := (a.compactPath_memLp hB j).sub (b.compactPath_memLp hB j)
  have hM : Martingale M F P := (a.process_martingale hB j).sub (b.process_martingale hB j)
  have h2 (t : ℝ≥0) : MemLp (M t) 2 P := (a.process_memLp hB j t).sub (b.process_memLp hB j t)
  have hpath : ∀ᵐ ω ∂P, ∀ t : Icc (0 : ℝ≥0) T, X ω t=M t ω := by
    filter_upwards [a.compactPath_ae hB j,b.compactPath_ae hB j] with ω ha hb
    intro t
    change a.compactPath hB j ω t-b.compactPath hB j ω t=
      a.process (B := B) j t ω-b.process (B := B) j t ω
    rw [ha t,hb t]
  have hbound := sourceWiener_continuous_doob P F M hM T X
    (fun t => hpath.mono (fun ω hω => hω t)) h2
  have hXi := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).mp hX
  have hreal := ofReal_integral_eq_lintegral_ofReal hXi
    (Eventually.of_forall (fun ω => sq_nonneg ‖X ω‖))
  rw [← hreal] at hbound
  have hbi := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤4*∫ ω, (M T ω)^2 ∂P)).mp hbound
  have hterm : M T=a.sum (B := B) j-b.sum (B := B) j := by
    change a.process (B := B) j T-b.process (B := B) j T=_
    rw [process_terminal,process_terminal]
  have hsum := sourceWiener_memLp_norm_sq P (a.sum (B := B) j-b.sum (B := B) j)
    ((a.sum_memLp hB j).sub (b.sum_memLp hB j))
  have hsum' : (∫ ω, (M T ω)^2 ∂P)=‖a.integralLp hB j-b.integralLp hB j‖^2 := by
    rw [hterm]
    have hh := hsum.trans (congrArg (fun f : Lp ℝ 2 P => ‖f‖^2)
      (MemLp.toLp_sub (a.sum_memLp hB j) (b.sum_memLp hB j)))
    simpa only [Real.norm_eq_abs,sq_abs,integralLp] using hh
  have hcompact := sourceWiener_memLp_norm_sq P X hX
  have hcompact' : (∫ ω, ‖X ω‖^2 ∂P)=‖a.compactLp hB j-b.compactLp hB j‖^2 := by
    have hh := hcompact.trans (congrArg (fun f : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P => ‖f‖^2)
      (MemLp.toLp_sub (a.compactPath_memLp hB j) (b.compactPath_memLp hB j)))
    simpa only [X,compactLp] using hh
  rw [hsum',hcompact'] at hbi
  nlinarith [norm_nonneg (a.compactLp hB j-b.compactLp hB j),
    norm_nonneg (a.integralLp hB j-b.integralLp hB j)]

end ItoSourceDyadicElement
end
end ProSto.Brownian
