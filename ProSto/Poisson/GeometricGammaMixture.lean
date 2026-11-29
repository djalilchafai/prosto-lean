import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Geometric

/-!
# Geometric mixtures of gamma densities

Source: `ch-poisson.tex`, proof of `mix-gam-negbin`, lines 1370–1395.

This module formalizes the displayed density-mixture calculation. The `n`th
term is the Gamma density for a sum of `n+1` exponential variables, weighted
by the geometric mass `p (1-p)^n`. Summing the exponential series gives the
Exponential density with rate `p * rate`; a countable partition and
independence then prove the law of a geometrically selected partial sum.
The identification of each fixed i.i.d. exponential partial sum with its
Gamma law is an explicit premise of that probabilistic theorem. The separate
Laplace-transform calculation formalizes the scalar geometric-series step,
not its conditional-expectation setup.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace ProSto.Poisson

/- The density displayed in the course for Gamma(n+1, λ), multiplied by the
geometric probability of count n+1. -/
private noncomputable def geometricGammaDensityTerm
    (rate p x : ℝ) (n : ℕ) : ℝ :=
  if 0 ≤ x then
    p * (1 - p) ^ n *
      (rate ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(rate * x)))
  else 0

/-- ENNReal-valued density of the geometric Gamma mixture. -/
private noncomputable def geometricGammaMixturePDF
    (rate p x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑' n : ℕ, geometricGammaDensityTerm rate p x n)

private noncomputable def geometricGammaMixtureENNPDF
    (p : unitInterval) (rate x : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
    ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x

private noncomputable def geometricGammaMeasureMixture
    (p : unitInterval) (rate : ℝ) : Measure ℝ :=
  Measure.sum (fun (n : ℕ) =>
    ENNReal.ofReal ((1 - p : ℝ) ^ n * p) •
      ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate)

private theorem gamma_pdf_integer_shape
    (rate x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x =
      ENNReal.ofReal
        (rate ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(rate * x))) := by
  rw [ProbabilityTheory.gammaPDF_of_nonneg hx]
  rw [Real.Gamma_nat_eq_factorial]
  have hxpow : ((n : ℝ) + 1 - 1) = (n : ℝ) := by ring
  have hrpow : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by norm_num
  rw [hxpow, Real.rpow_natCast, hrpow, Real.rpow_natCast]

private theorem ofReal_geometric_gamma_term_eq
    (p : unitInterval) (rate x : ℝ) (n : ℕ) :
    ENNReal.ofReal (geometricGammaDensityTerm rate p x n) =
      ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
        ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x := by
  have hw : 0 ≤ (1 - p : ℝ) ^ n * p :=
    mul_nonneg (pow_nonneg (by exact sub_nonneg.mpr p.2.2) n) p.2.1
  by_cases hx : 0 ≤ x
  · rw [geometricGammaDensityTerm, if_pos hx,
      gamma_pdf_integer_shape rate x n hx]
    rw [← ENNReal.ofReal_mul hw]
    congr 1
    ring
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [geometricGammaDensityTerm, if_neg hx,
      ProbabilityTheory.gammaPDF_of_neg hx']
    simp

private theorem geometricGammaDensityTerm_eq_expSeries
    (rate p x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    geometricGammaDensityTerm rate p x n =
      (p * rate * Real.exp (-(rate * x))) *
        ((rate * (1 - p) * x) ^ n / (n.factorial : ℝ)) := by
  simp only [geometricGammaDensityTerm, ite_eq_left hx]
  rw [pow_succ, mul_pow, mul_pow]
  ring

private theorem summable_geometricGammaDensityTerm
    (rate p x : ℝ) : Summable (geometricGammaDensityTerm rate p x) := by
  by_cases hx : 0 ≤ x
  · let z : ℝ := rate * (1 - p) * x
    have hz : Summable (fun n : ℕ => z ^ n / (n.factorial : ℝ)) := by
      have hs := NormedSpace.expSeries_summable' (𝕂 := ℝ) z
      convert hs using 1 <;> ext n <;>
        simp [z, div_eq_mul_inv, smul_eq_mul, mul_comm, mul_left_comm]
    have hscaled := hz.mul_left (p * rate * Real.exp (-(rate * x)))
    apply hscaled.congr
    intro n
    exact (geometricGammaDensityTerm_eq_expSeries rate p x n hx).symm
  · have hzero : geometricGammaDensityTerm rate p x = fun _ : ℕ => (0 : ℝ) := by
      funext n
      simp [geometricGammaDensityTerm, hx]
    rw [hzero]
    exact summable_zero

private theorem geometricGammaENNPDF_eq_real_tsum
    (p : unitInterval) (rate x : ℝ) (hrate : 0 < rate) :
    geometricGammaMixtureENNPDF p rate x = geometricGammaMixturePDF rate p x := by
  have hnonneg (n : ℕ) : 0 ≤ geometricGammaDensityTerm rate p x n := by
    by_cases hx : 0 ≤ x
    · simp only [geometricGammaDensityTerm, ite_eq_left hx]
      positivity [p.2.1, p.2.2, hrate]
    · simp [geometricGammaDensityTerm, hx]
  unfold geometricGammaMixtureENNPDF geometricGammaMixturePDF
  calc
    (∑' n : ℕ, ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
        ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x) =
      ∑' n : ℕ, ENNReal.ofReal (geometricGammaDensityTerm rate p x n) := by
        apply tsum_congr
        intro n
        exact (ofReal_geometric_gamma_term_eq p rate x n).symm
    _ = ENNReal.ofReal (∑' n : ℕ, geometricGammaDensityTerm rate p x n) :=
      (ENNReal.ofReal_tsum_of_nonneg hnonneg
        (summable_geometricGammaDensityTerm rate p x)).symm

/-- The source's geometric mixture of Gamma probability measures is the
measure with the mixed density, before identifying that density as
exponential. -/
private theorem geometricGammaMeasureMixture_eq_withDensity
    (p : unitInterval) (rate : ℝ) :
    geometricGammaMeasureMixture p rate =
      volume.withDensity (geometricGammaMixtureENNPDF p rate) := by
  have hmeas (n : ℕ) : Measurable (fun x : ℝ =>
      ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
        ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x) := by
    exact (measurable_const : Measurable (fun _ : ℝ =>
      ENNReal.ofReal ((1 - p : ℝ) ^ n * p))).mul
      (ENNReal.measurable_ofReal.comp
        (ProbabilityTheory.measurable_gammaPDFReal ((n : ℝ) + 1) rate))
  ext s hs
  unfold geometricGammaMeasureMixture
  rw [Measure.sum_apply _ hs, withDensity_apply _ hs]
  change (∑' n : ℕ,
      (ENNReal.ofReal ((1 - p : ℝ) ^ n * p) •
        ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) s) =
    ∫⁻ x, (∑' n : ℕ, ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
      ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x) ∂volume.restrict s
  rw [lintegral_tsum (fun n => (hmeas n).aemeasurable)]
  apply tsum_congr
  intro n
  rw [Measure.smul_apply, ProbabilityTheory.gammaMeasure, withDensity_apply _ hs]
  change ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
      (∫⁻ x in s, ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x ∂volume) =
    ∫⁻ x in s, ENNReal.ofReal ((1 - p : ℝ) ^ n * p) *
      ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate x ∂volume
  have hpdfmeas : Measurable (ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate) :=
    ENNReal.measurable_ofReal.comp
      (ProbabilityTheory.measurable_gammaPDFReal ((n : ℝ) + 1) rate)
  rw [lintegral_const_mul _ hpdfmeas]

/-- The explicit density mixture in the proof of `mix-gam-negbin` sums to the
exponential density with rate `p * λ`. The index `n` corresponds to the
course's geometric count `Y=n+1`. -/
theorem geometric_gamma_density_mixture
    (rate p x : ℝ) (hx : 0 ≤ x) :
    (∑' n : ℕ, geometricGammaDensityTerm rate p x n) =
      ProbabilityTheory.exponentialPDFReal (p * rate) x := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp only [ite_eq_left hx, Real.rpow_one, Real.Gamma_one, div_one, sub_self,
    Real.rpow_zero, mul_one]
  have hterm (n : ℕ) : geometricGammaDensityTerm rate p x n =
      (p * rate * Real.exp (-(rate * x))) *
        ((rate * (1 - p) * x) ^ n / (n.factorial : ℝ)) := by
    simp only [geometricGammaDensityTerm, ite_eq_left hx]
    rw [pow_succ, mul_pow, mul_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  have hseries (z : ℝ) : (∑' n : ℕ, z ^ n / (n.factorial : ℝ)) = Real.exp z := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hseries]
  calc
    p * rate * Real.exp (-(rate * x)) * Real.exp (rate * (1 - p) * x) =
        p * rate * (Real.exp (-(rate * x)) * Real.exp (rate * (1 - p) * x)) := by ring
    _ = p * rate * Real.exp (-(rate * x) + rate * (1 - p) * x) := by
      rw [Real.exp_add]
    _ = p * rate * Real.exp (-(p * rate * x)) := by
      congr 2
      ring

/-- For negative arguments all terms in the mixture vanish, matching the
exponential density's support. -/
theorem geometric_gamma_density_mixture_of_neg
    (rate p x : ℝ) (hx : x < 0) :
    (∑' n : ℕ, geometricGammaDensityTerm rate p x n) =
      ProbabilityTheory.exponentialPDFReal (p * rate) x := by
  rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
  simp only [ite_eq_right (not_le.mpr hx), Real.rpow_one, Real.Gamma_one, div_one,
    sub_self, Real.rpow_zero, mul_one]
  simp [geometricGammaDensityTerm, not_le_of_gt hx]

/-- Full pointwise equality of the geometric Gamma-density mixture and the
exponential density. -/
theorem geometric_gamma_density_mixture_all
    (rate p x : ℝ) :
    (∑' n : ℕ, geometricGammaDensityTerm rate p x n) =
      ProbabilityTheory.exponentialPDFReal (p * rate) x := by
  by_cases hx : 0 ≤ x
  · exact geometric_gamma_density_mixture rate p x hx
  · exact geometric_gamma_density_mixture_of_neg rate p x (lt_of_not_ge hx)

/-- The measure defined by the source's geometric mixture density is exactly
Mathlib's exponential measure with rate `p * rate`. This is the measure-level
version of the displayed density calculation. -/
theorem geometric_gamma_mixture_density_measure
    (rate p : ℝ) :
    volume.withDensity (geometricGammaMixturePDF rate p) =
      ProbabilityTheory.expMeasure (p * rate) := by
  have hpv : geometricGammaMixturePDF rate p =
      ProbabilityTheory.exponentialPDF (p * rate) := by
    funext x
    simp [geometricGammaMixturePDF, geometric_gamma_density_mixture_all,
      ProbabilityTheory.exponentialPDF]
  rw [hpv, ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
  rfl

/-- The countable geometric mixture of the Gamma(`n+1`, rate) laws is the
exponential law with rate `p * rate`. This is the source's mixture-density
step, now stated at the level of probability measures. -/
theorem geometric_gamma_measure_mixture_eq_expMeasure
    (p : unitInterval) (rate : ℝ) (hrate : 0 < rate) :
    geometricGammaMeasureMixture p rate =
      ProbabilityTheory.expMeasure ((p : ℝ) * rate) := by
  calc
    geometricGammaMeasureMixture p rate =
        volume.withDensity (geometricGammaMixtureENNPDF p rate) :=
      geometricGammaMeasureMixture_eq_withDensity p rate
    _ = volume.withDensity (ProbabilityTheory.exponentialPDF ((p : ℝ) * rate)) := by
      congr 1
      funext x
      rw [geometricGammaENNPDF_eq_real_tsum p rate x hrate,
        geometricGammaMixturePDF, geometric_gamma_density_mixture_all,
        ProbabilityTheory.exponentialPDF]
    _ = ProbabilityTheory.expMeasure ((p : ℝ) * rate) := by
      rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure]
      rfl

/-- Law of a geometrically selected Gamma partial sum. The hypotheses make
the probabilistic bridge explicit: each fixed partial sum already has its
Gamma law, and the count is independent of that partial sum. In the course,
these Gamma laws come from the i.i.d. exponential convolution statement; that
convolution derivation is a separate input here. `Y` counts failures, so the
selected sum has `Y+1` terms, matching the positive geometric convention. -/
theorem hasLaw_selected_gamma_sum
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : unitInterval) (rate : ℝ) (hrate : 0 < rate) (hp : p ≠ 0)
    (Y : Ω → ℕ) (S : ℕ → Ω → ℝ)
    (hYlaw : HasLaw Y (ProbabilityTheory.geometricMeasure p) μ)
    (hSlaw : ∀ n, HasLaw (S n)
      (ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate) μ)
    (hIndep : ∀ n, Y ⟂ᵢ[μ] S n)
    (hYmeas : Measurable Y) (hSmeas : ∀ n, Measurable (S n))
    (hSelectedMeas : Measurable (fun ω => S (Y ω) ω)) :
    HasLaw (fun ω => S (Y ω) ω)
      (ProbabilityTheory.expMeasure ((p : ℝ) * rate)) μ := by
  have hMap : μ.map (fun ω => S (Y ω) ω) = geometricGammaMeasureMixture p rate := by
    apply Measure.ext
    intro s hs
    let A : ℕ → Set Ω := fun n => Y ⁻¹' ({n} : Set ℕ) ∩ (S n) ⁻¹' s
    have hpre : {ω | S (Y ω) ω ∈ s} = ⋃ n, A n := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, A, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        exact ⟨Y ω, rfl, h⟩
      · rintro ⟨n, hn, h⟩
        simpa [hn] using h
    have hdisj : Pairwise (fun i j => Disjoint (A i) (A j)) := by
      intro i j hij
      refine Set.disjoint_left.2 ?_
      intro ω hi hj
      exact hij (hi.1.symm.trans hj.1)
    have hAmeas (n : ℕ) : MeasurableSet (A n) := by
      exact (measurableSet_singleton n).preimage hYmeas |>.inter
        ((hSmeas n hs))
    have hmeasure_union : μ (⋃ n, A n) = ∑' n, μ (A n) :=
      measure_iUnion hdisj hAmeas
    rw [Measure.map_apply_of_aemeasurable hSelectedMeas.aemeasurable hs]
    change μ {ω | S (Y ω) ω ∈ s} = _
    rw [hpre, hmeasure_union]
    calc
      (∑' n : ℕ, μ (A n)) =
          ∑' n : ℕ, ProbabilityTheory.geometricMeasure p {n} *
            ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate s := by
        apply tsum_congr
        intro n
        have hind := (hIndep n).measure_inter_preimage_eq_mul
          ({n} : Set ℕ) s (measurableSet_singleton n) hs
        change μ (Y ⁻¹' ({n} : Set ℕ) ∩ (S n) ⁻¹' s) = _
        rw [hind]
        have hYmass : μ (Y ⁻¹' ({n} : Set ℕ)) =
            ProbabilityTheory.geometricMeasure p {n} := by
          change μ {ω | Y ω = n} = _
          exact hYlaw.measure_eq (p := fun k : ℕ => k = n) (by simp)
        have hSmass : μ ((S n) ⁻¹' s) =
            ProbabilityTheory.gammaMeasure ((n : ℝ) + 1) rate s :=
          (hSlaw n).measure_eq hs
        rw [hYmass, hSmass]
      _ = geometricGammaMeasureMixture p rate s := by
        rw [geometricGammaMeasureMixture, Measure.sum_apply _ hs]
        apply tsum_congr
        intro n
        simp [Measure.smul_apply, ProbabilityTheory.geometricMeasure_singleton hp,
          smul_eq_mul, mul_comm]
  exact ⟨hSelectedMeas.aemeasurable,
    hMap.trans (geometric_gamma_measure_mixture_eq_expMeasure p rate hrate)⟩

/-- The numerical Laplace-transform series displayed as the alternative proof
of `mix-gam-negbin`: mix the `n+1`-fold exponential transform with the
geometric weights. -/
theorem geometric_gamma_laplace_mixture
    (rate p θ : ℝ) (hrate : 0 < rate) (hp : 0 < p) (hp_le : p ≤ 1)
    (hθ : 0 < θ) :
    (∑' n : ℕ, p * (1 - p) ^ n *
      (rate / (rate + θ)) ^ (n + 1)) = p * rate / (p * rate + θ) := by
  let q : ℝ := 1 - p
  let t : ℝ := rate / (rate + θ)
  let a : ℝ := q * t
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith : 0 < rate + θ)]
    linarith
  have ha0 : 0 ≤ a := mul_nonneg hq0 ht0.le
  have ha1 : a < 1 := by
    dsimp [a]
    calc
      q * t ≤ 1 * t := mul_le_mul_of_nonneg_right (le_of_lt hq1) ht0.le
      _ < 1 := by simpa only [one_mul] using ht1
  have hseries (n : ℕ) :
      p * q ^ n * t ^ (n + 1) = (p * t) * a ^ n := by
    dsimp [a]
    rw [pow_succ, mul_pow]
    ring
  calc
    (∑' n : ℕ, p * (1 - p) ^ n *
        (rate / (rate + θ)) ^ (n + 1)) =
        ∑' n : ℕ, (p * t) * a ^ n := by
          apply tsum_congr
          intro n
          simpa [q, t] using hseries n
    _ = (p * t) * ∑' n : ℕ, a ^ n := tsum_mul_left
    _ = (p * t) / (1 - a) := by
          rw [tsum_geometric_of_lt_one ha0 ha1]
          ring
    _ = p * rate / (p * rate + θ) := by
          dsimp [q, t, a]
          have hden : p * rate + θ ≠ 0 := by positivity
          have hsum : rate + θ ≠ 0 := by positivity
          field_simp [hden, hsum]
          rw [show rate + θ - rate * (1 - p) = p * rate + θ by ring]
          exact div_self hden

end ProSto.Poisson
