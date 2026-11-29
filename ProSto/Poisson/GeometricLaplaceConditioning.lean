import ProSto.Poisson.GammaIidSumLaw
import ProSto.Poisson.GeometricGammaMixture
import ProSto.Poisson.CompetingExponentialClockIntegral

/-!
# Laplace transform of a geometrically selected exponential sum

Source: the alternative Laplace-transform argument in `ch-poisson.tex`,
proof of `mix-gam-negbin`, lines 1385–1395. This module records the
conditional-on-the-count mixture at the level of laws and expectations.
The explicit conditional-expectation operator identity from the prose is
not asserted here; the count/partial-sum independence needed for the mixture
is an explicit hypothesis for each fixed partial sum.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

private def expPartialSum {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.range (n + 1), X i ω

/-- The expectation-level Laplace identity for a geometrically selected sum.
`Y` is the zero-based failure count, so the selected sum has `Y+1` terms,
matching the positive-integer geometric convention in the course. The
independence assumptions `hCountSumIndep` are the fixed-count conditioning
step; the exponential laws of each partial sum are derived from `hIndepX`.
-/
theorem laplace_transform_geometric_selected_exp_sum
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Y : Ω → ℕ)
    (p : unitInterval) (rate θ : ℝ)
    (hrate : 0 < rate) (hp : p ≠ 0) (hθ : 0 < θ)
    (hIndepX : iIndepFun X μ)
    (hExp : ∀ i, HasLaw (X i) (ProbabilityTheory.expMeasure rate) μ)
    (hCountLaw : HasLaw Y (ProbabilityTheory.geometricMeasure p) μ)
    (hCountSumIndep : ∀ n, Y ⟂ᵢ[μ] expPartialSum X n)
    (hYmeas : Measurable Y)
    (hSmeas : ∀ n, Measurable (expPartialSum X n))
    (hSelectedMeas : Measurable (fun ω => expPartialSum X (Y ω) ω)) :
    (∫ ω, Real.exp (-θ * expPartialSum X (Y ω) ω) ∂μ) =
      (p : ℝ) * rate / ((p : ℝ) * rate + θ) := by
  have hSlaw : ∀ n, HasLaw (expPartialSum X n)
      (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) μ := by
    intro n
    change HasLaw (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω)
      (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) μ
    exact hasLaw_partialSum_exp_iid μ X rate hrate hIndepX hExp n
  have hSelectedLaw := hasLaw_selected_gamma_sum μ p rate hrate hp Y
    (expPartialSum X) hCountLaw hSlaw hCountSumIndep hYmeas hSmeas hSelectedMeas
  have hmap : μ.map (fun ω => expPartialSum X (Y ω) ω) =
      ProbabilityTheory.expMeasure ((p : ℝ) * rate) := hSelectedLaw.map_eq
  have hIntegrand : AEStronglyMeasurable (fun x : ℝ => Real.exp (-θ * x))
      (μ.map (fun ω => expPartialSum X (Y ω) ω)) := by
    rw [hmap]
    exact (show Continuous (fun x : ℝ => Real.exp (-θ * x)) by fun_prop)
      |>.aestronglyMeasurable
  calc
    (∫ ω, Real.exp (-θ * expPartialSum X (Y ω) ω) ∂μ) =
        ∫ x, Real.exp (-θ * x) ∂μ.map (fun ω => expPartialSum X (Y ω) ω) :=
      (MeasureTheory.integral_map hSelectedLaw.aemeasurable hIntegrand).symm
    _ = ∫ x, Real.exp (-θ * x) ∂ProbabilityTheory.expMeasure ((p : ℝ) * rate) := by
      rw [hmap]
    _ = ((p : ℝ) * rate) / ((p : ℝ) * rate + θ) := by
      have hp0 : 0 < (p : ℝ) := by
        by_contra hn
        have hpval : 0 ≤ (p : ℝ) := p.2.1
        have hpzero : (p : ℝ) = 0 := le_antisymm (le_of_not_gt hn) hpval
        exact hp (Subtype.ext hpzero)
      exact integral_exp_neg_mul_expMeasure (mul_pos hp0 hrate) hθ

/-- The numerical series at the end of the source's conditional-Laplace
calculation. This is kept as a separate scalar theorem: the preceding
expectation theorem supplies the probabilistic bridge. -/
theorem geometric_selected_laplace_series
    (p rate θ : ℝ) (hp : 0 < p) (hp_le : p ≤ 1)
    (hrate : 0 < rate) (hθ : 0 < θ) :
    (∑' n : ℕ, p * (1 - p) ^ n *
      (rate / (rate + θ)) ^ (n + 1)) = p * rate / (p * rate + θ) :=
  geometric_gamma_laplace_mixture rate p θ hrate hp hp_le hθ

/-- The selected-sum Laplace expectation equals the geometric series written
in the source. The proof factors through the already established output law;
it does not claim a pointwise `condExp` identity. -/
theorem laplace_transform_geometric_selected_exp_sum_eq_series
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (Y : Ω → ℕ)
    (p : unitInterval) (rate θ : ℝ)
    (hrate : 0 < rate) (hp : p ≠ 0) (hθ : 0 < θ)
    (hIndepX : iIndepFun X μ)
    (hExp : ∀ i, HasLaw (X i) (ProbabilityTheory.expMeasure rate) μ)
    (hCountLaw : HasLaw Y (ProbabilityTheory.geometricMeasure p) μ)
    (hCountSumIndep : ∀ n, Y ⟂ᵢ[μ] expPartialSum X n)
    (hYmeas : Measurable Y)
    (hSmeas : ∀ n, Measurable (expPartialSum X n))
    (hSelectedMeas : Measurable (fun ω => expPartialSum X (Y ω) ω)) :
    (∫ ω, Real.exp (-θ * expPartialSum X (Y ω) ω) ∂μ) =
      ∑' n : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ n *
        (rate / (rate + θ)) ^ (n + 1) := by
  have hp0 : 0 < (p : ℝ) := by
    by_contra hn
    have hpval : 0 ≤ (p : ℝ) := p.2.1
    have hpzero : (p : ℝ) = 0 := le_antisymm (le_of_not_gt hn) hpval
    exact hp (Subtype.ext hpzero)
  calc
    (∫ ω, Real.exp (-θ * expPartialSum X (Y ω) ω) ∂μ) =
        (p : ℝ) * rate / ((p : ℝ) * rate + θ) :=
      laplace_transform_geometric_selected_exp_sum μ X Y p rate θ hrate hp hθ
        hIndepX hExp hCountLaw hCountSumIndep hYmeas hSmeas hSelectedMeas
    _ = ∑' n : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ n *
          (rate / (rate + θ)) ^ (n + 1) := by
      symm
      exact geometric_selected_laplace_series (p : ℝ) rate θ hp0 p.2.2 hrate hθ

end ProSto.Poisson
