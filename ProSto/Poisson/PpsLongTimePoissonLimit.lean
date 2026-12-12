import ProSto.Poisson.PpsLongTimePoissonCharacteristic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Long-time Poisson central limit theorem: characteristic functions and Lévy

Source: `ch-poisson.tex`, theorem `pps-lgn-tlc`, lines 979–982. As in the
text, the proof uses the exact Poisson characteristic function and its
second-order exponential expansion, then Lévy's continuity theorem. No iid
central limit theorem is used.

The real parameter is handled by first proving the characteristic-function
limit along every sequence `tₙ → +∞`. Lévy gives weak convergence along each
such sequence, and Mathlib's sequential criterion for `atTop ℝ` identifies the
continuous-parameter limit. This sequential criterion is only a topological
way to pass from the sequential statement to the same characteristic-function
argument as in the source.

The law is defined to be a point mass when `t ≤ 0`, so it is a probability
measure for every real parameter; this arbitrary extension has no bearing on
the limit at `+∞`. The case `λ = 0` is included: the exact characteristic
function is constantly `1`, the characteristic function of `gaussianReal 0 0`.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Real Topology

namespace ProSto.Poisson

/-- The Poisson fluctuation law, as a probability measure. For nonpositive
parameters the definition is an innocuous point-mass extension; the source
uses only `t > 0`. -/
noncomputable def longTimePoissonFluctuationLaw (lam t : ℝ) : ProbabilityMeasure ℝ := by
  classical
  by_cases ht : 0 < t
  · exact ((Po(ℝ, Real.toNNReal (lam * t))).toProbabilityMeasure).map
      (fun x : ℝ => (x - lam * t) / Real.sqrt t)
  · exact (Measure.dirac (0 : ℝ)).toProbabilityMeasure

/-- The scalar exponential in the exact characteristic function has the
Gaussian limit along every divergent sequence of positive times. -/
theorem tendsto_longTimePoisson_exponent
    (lam ξ : ℝ) (hlam : 0 ≤ lam) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) :
    Tendsto
      (fun n : ℕ =>
        (lam * t n : ℂ) * (Complex.exp ((ξ / Real.sqrt (t n)) * I) - 1) -
          (((lam * t n) / Real.sqrt (t n)) * ξ) * I)
      atTop (𝓝 (-(lam * ξ ^ 2 : ℝ) / 2 : ℂ)) := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < t n := by
    exact ht.eventually (eventually_gt_atTop 0)
  by_cases hξ : ξ = 0
  · simp [hξ]
  · let z : ℕ → ℂ := fun n => (ξ / Real.sqrt (t n)) * I
    let R : ℕ → ℂ := fun n => Complex.exp (z n) - (1 + z n + (z n) ^ 2 / 2)
    have hz : Tendsto z atTop (𝓝 0) := by
      dsimp [z]
      have hs : Tendsto (fun n : ℕ => Real.sqrt (t n)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp ht
      have hi : Tendsto (fun n : ℕ => (Real.sqrt (t n))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hs
      have hreal : Tendsto (fun n : ℕ => ξ * (Real.sqrt (t n))⁻¹) atTop
          (𝓝 (0 : ℝ)) := by simpa using hi.const_mul ξ
      have hcomplex : Tendsto
          (fun n : ℕ => ((ξ * (Real.sqrt (t n))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have hmul : Tendsto (fun n => ((ξ * (Real.sqrt (t n))⁻¹ : ℝ) : ℂ) * I)
          atTop (𝓝 0) := by
        have hcont : Continuous (fun w : ℂ => w * I) := continuous_id.mul continuous_const
        have hh := hcont.continuousAt.tendsto.comp hcomplex
        convert hh using 1 <;> ext n <;> simp
      simpa [div_eq_mul_inv, mul_assoc, z] using hmul
    have hrem : (fun n => R n) =o[atTop] fun n => (z n) ^ 2 := by
      have hTaylor := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz
      have hpoly : (fun w : ℂ => ∑ i ∈ Finset.range (2 + 1), w ^ i / (↑i.factorial : ℂ)) =
          fun w => 1 + w + w ^ 2 / 2 := by
        funext w
        norm_num [Finset.sum_range_succ]
      convert hTaylor using 1
      · ext n
        simp [R, Finset.sum_range_succ]
      · ext n
        rfl
    have hratio : Tendsto (fun n => R n / (z n) ^ 2) atTop (𝓝 0) := by
      have h := hrem.tendsto_inv_smul_nhds_zero
      convert h using 1 <;> ext n <;> simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    have hz_ne : ∀ᶠ n : ℕ in atTop, z n ≠ 0 := by
      filter_upwards [hpos] with n hn
      dsimp [z]
      apply mul_ne_zero
      · have hξC : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
        have hsqrtC : (Real.sqrt (t n) : ℂ) ≠ 0 := by
          exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 hn))
        exact div_ne_zero hξC hsqrtC
      · exact Complex.I_ne_zero
    have hscale : Tendsto (fun n => (t n : ℂ) * (z n) ^ 2) atTop
        (𝓝 (-(ξ : ℂ) ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hpos] with n hn
      dsimp [z]
      have hsqrt : Real.sqrt (t n) ^ 2 = t n := Real.sq_sqrt hn.le
      have hsqrtC : (Real.sqrt (t n) : ℂ) ^ 2 = (t n : ℂ) := by exact_mod_cast hsqrt
      rw [div_eq_mul_inv, mul_pow, ← mul_assoc, Complex.I_sq]
      push_cast
      field_simp [ne_of_gt (Real.sqrt_pos.2 hn)]
      rw [hsqrtC]
    have herror : Tendsto (fun n => (lam * t n : ℂ) * R n) atTop (𝓝 0) := by
      have hratio' : Tendsto (fun n => R n / (z n) ^ 2) atTop (𝓝 0) := hratio
      have hproduct : Tendsto
          (fun n => ((lam * t n : ℂ) * (z n) ^ 2) * (R n / (z n) ^ 2))
          atTop (𝓝 0) := by
        convert (hscale.const_mul (lam : ℂ)).mul hratio' using 1 <;>
          ext n <;> ring_nf
      refine hproduct.congr' ?_
      filter_upwards [hz_ne] with n hn
      field_simp
    have he : Tendsto (fun n =>
          (lam * t n : ℂ) * (Complex.exp (z n) - 1) -
            (((lam * t n) / Real.sqrt (t n)) * ξ) * I) atTop
          (𝓝 (-(lam * ξ ^ 2 : ℝ) / 2 : ℂ)) := by
      have hmain : Tendsto (fun n => (lam * t n : ℂ) * ((z n) ^ 2 / 2)) atTop
            (𝓝 (-(lam * ξ ^ 2 : ℝ) / 2 : ℂ)) := by
        convert (hscale.const_mul (lam : ℂ)).div_const (2 : ℂ) using 1 <;>
          norm_num <;> ring_nf
      have hdecomp : (fun n : ℕ =>
          (lam * t n : ℂ) * (Complex.exp (z n) - 1) -
            (((lam * t n) / Real.sqrt (t n)) * ξ) * I) =ᶠ[atTop]
          (fun n => (lam * t n : ℂ) * ((z n) ^ 2 / 2) +
            (lam * t n : ℂ) * R n) := by
        filter_upwards [hpos] with n hn
        dsimp [R, z]
        have hsqrt : Real.sqrt (t n) ^ 2 = t n := Real.sq_sqrt hn.le
        have hsqrtC : (Real.sqrt (t n) : ℂ) ^ 2 = (t n : ℂ) := by exact_mod_cast hsqrt
        field_simp [ne_of_gt (Real.sqrt_pos.2 hn), hsqrtC]
        ring_nf
      simpa using (hmain.add herror).congr' hdecomp.symm
    simpa [z] using he

/-- Along every sequence of positive times diverging to infinity, the exact
characteristic functions converge to the Gaussian characteristic function. -/
theorem tendsto_longTimePoisson_charFun_seq
    (lam ξ : ℝ) (hlam : 0 ≤ lam) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) :
    Tendsto
      (fun n : ℕ => charFun (longTimePoissonFluctuationLaw lam (t n)) ξ)
      atTop (𝓝 (charFun (gaussianReal 0 (Real.toNNReal lam)) ξ)) := by
  have hExp := (Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_longTimePoisson_exponent lam ξ hlam t ht))
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < t n := ht.eventually (eventually_gt_atTop 0)
  have hcf : ∀ᶠ n : ℕ in atTop,
      charFun (longTimePoissonFluctuationLaw lam (t n)) ξ =
        Complex.exp ((lam * t n : ℂ) *
          (Complex.exp ((ξ / Real.sqrt (t n)) * I) - 1) -
            (((lam * t n) / Real.sqrt (t n)) * ξ) * I) := by
    filter_upwards [hpos] with n hn
    rw [longTimePoissonFluctuationLaw]
    simp only [dite_eq_left hn, ProbabilityMeasure.toMeasure_map]
    exact charFun_longTimePoissonFluctuationLaw lam (t n) ξ hlam hn
  have htarget : charFun (gaussianReal 0 (Real.toNNReal lam)) ξ =
      Complex.exp (-(lam * ξ ^ 2 : ℝ) / 2 : ℂ) := by
    rw [charFun_gaussianReal]
    have hcoe : (Real.toNNReal lam : ℝ) = lam := Real.coe_toNNReal lam hlam
    rw [hcoe]
    push_cast
    ring_nf
  have hconv : Tendsto (fun n : ℕ =>
      charFun (longTimePoissonFluctuationLaw lam (t n)) ξ) atTop
      (𝓝 (Complex.exp (-(lam * ξ ^ 2 : ℝ) / 2 : ℂ))) :=
    hExp.congr' (EventuallyEq.symm hcf)
  simpa [htarget] using hconv

/-- At rate zero the exact Poisson characteristic function is constantly one;
this is also the characteristic function of the degenerate Gaussian at zero. -/
theorem charFun_longTimePoisson_zero_rate
    (t ξ : ℝ) (ht : 0 < t) :
    charFun (longTimePoissonFluctuationLaw 0 t) ξ = 1 := by
  rw [longTimePoissonFluctuationLaw]
  simp only [dite_eq_left ht, ProbabilityMeasure.toMeasure_map]
  change charFun (centeredScaledPoissonLaw (0 * t) (Real.sqrt t)) ξ = 1
  rw [charFun_longTimePoissonFluctuationLaw 0 t ξ (by norm_num) ht]
  simp

/-- The zero-variance Gaussian is the same degenerate characteristic-function
limit. -/
theorem charFun_gaussianReal_zero_variance (ξ : ℝ) :
    charFun (gaussianReal 0 0) ξ = 1 := by
  rw [charFun_gaussianReal]
  simp

/-- Lévy's theorem gives convergence in distribution along every divergent
sequence of times. -/
theorem tendsto_longTimePoisson_law_seq
    (lam : ℝ) (hlam : 0 ≤ lam) (t : ℕ → ℝ)
    (ht : Tendsto t atTop atTop) :
    Tendsto (fun n : ℕ => longTimePoissonFluctuationLaw lam (t n)) atTop
      (𝓝 ((gaussianReal 0 (Real.toNNReal lam)).toProbabilityMeasure)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  exact tendsto_longTimePoisson_charFun_seq lam ξ hlam t ht

/-- The source's continuous-parameter convergence in law, obtained by applying
the sequential criterion to the sequential Lévy result. -/
theorem tendsto_longTimePoisson_law_atTop
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Tendsto (fun t : ℝ => longTimePoissonFluctuationLaw lam t) atTop
      (𝓝 ((gaussianReal 0 (Real.toNNReal lam)).toProbabilityMeasure)) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro t ht
  convert tendsto_longTimePoisson_law_seq lam hlam t ht using 1
  ext n
  rfl

end ProSto.Poisson
