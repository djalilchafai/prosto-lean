import ProSto.Gaussian.DarmoisSkitovichMollifiedLocalEquation
import ProSto.Gaussian.DarmoisSkitovichUniformSmoothPolynomial
import ProSto.Gaussian.DarmoisSkitovichPolynomialLimit

/-! A continuous real function satisfying a genuine local iterated finite-
difference equation is an actual polynomial near zero. Smoothness is removed
by concrete compactly supported normalized convolutions and a proved closed
finite-dimensional range argument. -/
open Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_continuous_local_polynomial (n : ℕ) (f : ℝ → ℝ)
    (hf : Continuous f)
    (hz : ∀ᶠ z : ℝ × (Fin (n+1) → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0) :
    ∃ r > 0, ∃ c : Fin (n+1) → ℝ, ∀ x : ℝ, |x| < r →
      f x = ∑ i, c i * x^(i:ℕ) := by
  rw [nhds_prod_eq] at hz
  obtain ⟨U,hU,V,hV,hUV⟩ := eventually_prod_iff.mp hz
  obtain ⟨R,hR,hUR⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨d,hd,hVd⟩ := Metric.mem_nhds_iff.mp hV
  have hraw (x : ℝ) (hx : |x| < R) (h : Fin (n+1) → ℝ) (hh : ∀ i, |h i| < d) :
      darmoisSkitovichIteratedDifference (List.ofFn h) f x = 0 := by
    apply hUV (hUR (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hx))
    apply hVd
    rw [Metric.mem_ball,dist_pi_lt_iff hd]
    simpa only [Pi.zero_apply,Real.dist_eq,sub_zero] using hh
  have hOut : ∀ᶠ m : ℕ in atTop, (darmoisSkitovichBump m).rOut < R/2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun m : ℕ => 1/((m:ℝ)+1))
      atTop (𝓝 0)).eventually_lt_const (by linarith)
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hOut
  let I := {x : ℝ // |x| < R/2}
  let F : ℕ → I → ℝ := fun k x => darmoisSkitovichMollify (m₀+k) f x
  have hPoly (k : ℕ) : ∃ c : Fin (n+1) → ℝ, ∀ x : I,
      F k x = ∑ i, c i * (x:ℝ)^(i:ℕ) := by
    let g := darmoisSkitovichMollify (m₀+k) f
    have hg := darmoisSkitovichMollify_contDiff (m₀+k) f hf
    have hgD (x : ℝ) (hx : |x| < R/2) (h : Fin (n+1) → ℝ) (hh : ∀ i, |h i| < d) :
        darmoisSkitovichIteratedDifference (List.ofFn h) g x = 0 :=
      darmoisSkitovich_mollified_local_equation (n+1) (m₀+k) f hf R (R/2) d
        (by have hlt := hm₀ (m₀+k) (by omega); linarith) hraw x hx h hh
    refine ⟨fun i => ((i:ℕ).factorial:ℝ)⁻¹ * iteratedDeriv (i:ℕ) g 0,fun x => ?_⟩
    have hp := darmoisSkitovich_uniform_smooth_polynomial n g hg (R/2) d hd hgD x x.prop
    calc
      F k x = ∑ j ∈ Finset.range (n+1),
          (((j.factorial:ℝ)⁻¹ * (x:ℝ)^j) * iteratedDeriv j g 0) := hp
      _ = ∑ i : Fin (n+1),
          ((((i:ℕ).factorial:ℝ)⁻¹ * (x:ℝ)^(i:ℕ)) * iteratedDeriv (i:ℕ) g 0) :=
        (Fin.sum_univ_eq_sum_range (fun j =>
          (((j.factorial:ℝ)⁻¹ * (x:ℝ)^j) * iteratedDeriv j g 0)) (n+1)).symm
      _ = _ := by apply Finset.sum_congr rfl; intro i _; ring
  have hm : Tendsto (fun k : ℕ => m₀+k) atTop atTop :=
    tendsto_atTop_mono (fun k : ℕ => by change k ≤ m₀+k; omega) tendsto_id
  have ht (x : I) : Tendsto (fun k => F k x) atTop (𝓝 (f x)) :=
    (darmoisSkitovichMollify_tendsto f hf x).comp hm
  obtain ⟨c,hc⟩ := darmoisSkitovich_polynomial_pointwise_limit n
    (fun x : I => (x:ℝ)) F (fun x : I => f x) hPoly ht
  exact ⟨R/2,by linarith,c,fun x hx => hc ⟨x,hx⟩⟩

end ProSto.Gaussian
