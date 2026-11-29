import ProSto.Gaussian.DarmoisSkitovichContinuousLocalPolynomial
import ProSto.Gaussian.DarmoisSkitovichLocalContinuousExtension
import ProSto.Gaussian.DarmoisSkitovichLocalDifferenceCongruence

/-! Fully local continuous finite-difference classification. No global
continuity or smoothness premise is needed. The original characteristic
logarithmic modulus meets the local continuity premise without moments. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_local_polynomial_characterization (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ᶠ x in 𝓝 (0:ℝ), ContinuousAt f x)
    (hz : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0) :
    ∃ r > 0, ∃ c : Fin (n+1) → ℝ, ∀ x : ℝ, |x| < r →
      f x = ∑ i, c i * x^(i:ℕ) := by
  obtain ⟨g,hgf⟩ := darmoisSkitovich_continuous_germ_extension f hf
  have hgD : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) (g:ℝ→ℝ) z.1 = 0 := by
    filter_upwards [darmoisSkitovichIteratedDifference_eventually_congr (g:ℝ→ℝ) f hgf (n+1),hz]
      with z h₁ h₂
    exact h₁.trans h₂
  obtain ⟨r,hr,c,hc⟩ := darmoisSkitovich_continuous_local_polynomial n (g:ℝ→ℝ) g.continuous hgD
  have he : ∀ᶠ x in 𝓝 (0:ℝ), f x = ∑ i, c i * x^(i:ℕ) := by
    filter_upwards [hgf,Metric.ball_mem_nhds (0:ℝ) hr] with x he hx
    have hx' : |x| < r := by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx
    exact he.symm.trans (hc x hx')
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨ε,hε,c,fun x hx => hball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx)⟩

theorem darmoisSkitovich_logModulus_polynomial_of_local_differences
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (hz : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2)
        (darmoisSkitovichLogModulus μ) z.1 = 0) :
    ∃ r > 0, ∃ c : Fin (n+1) → ℝ, ∀ x : ℝ, |x| < r →
      darmoisSkitovichLogModulus μ x = ∑ i, c i * x^(i:ℕ) :=
  darmoisSkitovich_local_polynomial_characterization n _
    (darmoisSkitovichLogModulus_locally_continuous μ) hz

end ProSto.Gaussian
