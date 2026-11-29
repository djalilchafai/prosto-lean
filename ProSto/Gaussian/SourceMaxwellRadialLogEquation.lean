import ProSto.Gaussian.GaussianIsotropicCanonicalProduct

/-! The consequence of the radial and additive formulas for the logarithm of
a density in Maxwell's proof, `ch-gaussiennes.tex`, lines 420–425. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace ProSto.Gaussian

/-- Starting with the two log-density representations obtained in the
preceding lines, the radial function has one derivative on all positive
radii and is affine up to radius zero. Its coefficient, the normalization
of the density, and the resulting Gaussian covariance are explicit. -/
theorem maxwell_radial_additive_log_density_classification
    {n : ℕ} (hn : 2 ≤ n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) (hpos : ∀ x, 0 < f x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (g : ℝ → ℝ) (h : Fin n → ℝ → ℝ)
    (hgc : ContinuousOn g (Set.Ici 0)) (hgd : ∀ u, 0 < u → DifferentiableAt ℝ g u)
    (hhd : ∀ i t, DifferentiableAt ℝ (h i) t)
    (hrad : ∀ x, Real.log (f x) = g (∑ i, x i ^ 2))
    (hprod : ∀ x, Real.log (f x) = ∑ i, h i (x i)) :
    ∃ a b : ℝ, a < 0 ∧ (∀ u, 0 < u → deriv g u = a) ∧
      (∀ u, 0 ≤ u → g u = a * u + b) ∧
      (∀ x, f x = Real.exp (a * (∑ i, x i ^ 2) + b)) ∧
      Real.exp b = (-a / Real.pi) ^ ((n : ℝ) / 2) ∧
      μ.map (WithLp.toLp 2) =
        multivariateGaussian 0 ((-1 / (2 * a)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  obtain ⟨a, b, ha, hform, hnorm, hLaw⟩ := maxwell_radial_product_density_gaussian
    hn μ f hf hpos hμ g h hgc hgd hhd hrad hprod
  have haff (u : ℝ) (hu : 0 ≤ u) : g u = a * u + b := by
    let i : Fin n := ⟨0, by omega⟩
    let x : Fin n → ℝ := Pi.single i (Real.sqrt u)
    have hs : (∑ j, x j ^ 2) = u := by
      rw [Finset.sum_eq_single i]
      · simp [x, Real.sq_sqrt hu]
      · intro j _ hji
        simp [x, Pi.single_eq_of_ne hji]
      · simp
    have he := (hrad x).symm
    rw [hform x, Real.log_exp, hs] at he
    exact he
  have hder (u : ℝ) (hu : 0 < u) : deriv g u = a := by
    have he : g =ᶠ[𝓝 u] (fun t => a * t + b) := by
      filter_upwards [lt_mem_nhds hu] with t ht
      exact haff t ht.le
    rw [he.deriv_eq]
    simp
  refine ⟨a, b, ha, hder, haff, hform, hnorm, ?_⟩
  rw [hLaw]
  exact (gaussianIsotropic_canonical_product n (maxwellIsotropicVariance a ha)).symm

end ProSto.Gaussian
