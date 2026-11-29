import ProSto.Brownian.LLIGaussianMillsLower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! Source LLIMB: the logarithmic Gaussian thresholds have a divergent sum
when their squared-log exponent q is below one. Derive the comparison from
Mills and log=o(x^ε), rather than assuming divergence of the source events. -/
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliGaussianTailConstant : ℝ := 1/(2*Real.sqrt (2*Real.pi))
def lliGaussianLogRadius (C q : ℝ) (n : ℕ) : ℝ := Real.sqrt (2*q*Real.log ((n : ℝ)*C))

lemma lliGaussianTailConstant_pos : 0 < lliGaussianTailConstant := by
  unfold lliGaussianTailConstant
  positivity

lemma lliGaussianLogRadius_tendsto (C q : ℝ) (hC : 0 < C) (hq : 0 < q) :
    Tendsto (lliGaussianLogRadius C q) atTop atTop := by
  have hX : Tendsto (fun n : ℕ => (n : ℝ)*C) atTop atTop :=
    Tendsto.atTop_mul_const hC tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp hX
  have ha := Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2*q) hl
  change Tendsto (fun n : ℕ => Real.sqrt (2*q*Real.log ((n : ℝ)*C))) atTop atTop
  simpa only [Function.comp_def] using Real.tendsto_sqrt_atTop.comp ha

/-- Eventual lower comparison with a genuine divergent power sequence. -/
lemma lli_gaussian_log_tail_power_lower (C q : ℝ) (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (lliGaussianTailConstant * ((n : ℝ)*C)^(-((q+1)/2))) ≤
        (gaussianReal 0 1) (Ici (lliGaussianLogRadius C q n)) := by
  have hK := lliGaussianTailConstant_pos
  let ε : ℝ := (1-q)/2
  let p : ℝ := (q+1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hX : Tendsto (fun n : ℕ => (n : ℝ)*C) atTop atTop :=
    Tendsto.atTop_mul_const hC tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < 2*ε by positivity)).comp_tendsto hX
  have hbound := hsmall.bound (show 0 < 1/(2*q) by positivity)
  have hradius := (lliGaussianLogRadius_tendsto C q hC hq).eventually (eventually_ge_atTop 1)
  filter_upwards [hbound, hX.eventually (eventually_gt_atTop 1), hradius] with n hb hx hr
  let x : ℝ := (n : ℝ)*C
  let r : ℝ := lliGaussianLogRadius C q n
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hsq : r^2 = 2*q*Real.log x := Real.sq_sqrt (by positivity)
  have hb' : Real.log x ≤ x^(2*ε)/(2*q) := by
    have hh : |Real.log x| ≤ (1/(2*q))*|x^(2*ε)| := by
      simpa only [Real.norm_eq_abs, Function.comp_def] using hb
    rw [abs_of_pos hl, abs_of_pos (Real.rpow_pos_of_pos hxpos _)] at hh
    simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using hh
  have harg : 2*q*Real.log x ≤ x^(2*ε) := by
    have hh := (le_div_iff₀ (show 0 < 2*q by positivity)).mp hb'
    nlinarith
  have hpow : (x^ε)^2 = x^(2*ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    congr 1
    ring
  have hrle : r ≤ x^ε := by
    have hp := Real.rpow_pos_of_pos hxpos ε
    nlinarith
  have hφ : gaussianPDFReal 0 1 r = (Real.sqrt (2*Real.pi))⁻¹*x^(-q) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, hsq, Real.rpow_def_of_pos hxpos]
    congr 2
    ring
  have hid : lliGaussianTailConstant*x^(-p) = lliGaussianTailConstant*x^(-q)/x^ε := by
    rw [mul_div_assoc, ← Real.rpow_sub hxpos]
    congr 1
    congr 1
    dsimp [p, ε]
    ring
  have hdiv := div_le_div_of_nonneg_left
    (show 0 ≤ lliGaussianTailConstant*x^(-q) by positivity) hrpos hrle
  have hreal : lliGaussianTailConstant*x^(-p) ≤ gaussianPDFReal 0 1 r/(2*r) := by
    calc
      lliGaussianTailConstant*x^(-p) = lliGaussianTailConstant*x^(-q)/x^ε := hid
      _ ≤ lliGaussianTailConstant*x^(-q)/r := hdiv
      _ = gaussianPDFReal 0 1 r/(2*r) := by
        rw [hφ]
        unfold lliGaussianTailConstant
        field_simp
  exact (ENNReal.ofReal_le_ofReal hreal).trans (lli_gaussian_tail_lower r hr)

/-- Any finite-valued nonnegative sequence with this eventual power lower
bound has infinite sum; the finite prefix needs no special convention. -/
lemma lli_tsum_eq_top_of_eventual_power_lower (C K p : ℝ)
    (hC : 0 < C) (hK : 0 < K) (hp : p ≤ 1)
    (g : ℕ → ℝ≥0∞) (hg : ∀ n, g n ≠ ∞)
    (hbound : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (K*((n : ℝ)*C)^(-p)) ≤ g n) :
    (∑' n : ℕ, g n) = ∞ := by
  let f : ℕ → ℝ := fun n => K*((n : ℝ)*C)^(-p)
  have hnot : ¬ Summable f := by
    intro hs
    let D : ℝ := K*C^(-p)
    have hD : 0 < D := mul_pos hK (Real.rpow_pos_of_pos hC _)
    have he (n : ℕ) : f n = D*(n : ℝ)^(-p) := by
      dsimp [f,D]
      rw [Real.mul_rpow (Nat.cast_nonneg n) hC.le]
      ring
    have hfun : f = (fun n : ℕ => D*(n : ℝ)^(-p)) := funext he
    have hs' : Summable (fun n : ℕ => D*(n : ℝ)^(-p)) := by rwa [hfun] at hs
    have hn := (summable_mul_left_iff hD.ne').mp hs'
    have hh := Real.summable_nat_rpow.mp hn
    linarith
  by_contra hsum
  have hs := ENNReal.summable_toReal hsum
  obtain ⟨N,hN⟩ := eventually_atTop.mp hbound
  have hreal (n : ℕ) : f (n+N) ≤ (g (n+N)).toReal := by
    have hh := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hg (n+N))).mpr
      (hN (n+N) (by omega))
    have hf : 0 ≤ f (n+N) := by dsimp [f]; positivity
    change (ENNReal.ofReal (f (n+N))).toReal ≤ _ at hh
    rw [ENNReal.toReal_ofReal hf] at hh
    exact hh
  have htail := (summable_nat_add_iff N).mpr hs
  have hf_tail : Summable (fun n => f (n+N)) :=
    htail.of_nonneg_of_le (fun n => by dsimp [f]; positivity) hreal
  exact hnot ((summable_nat_add_iff N).mp hf_tail)

/-- The exact divergence needed for the second source Borel--Cantelli step. -/
theorem lli_gaussian_log_tail_tsum_eq_top (C q : ℝ) (hC : 0 < C) (hq : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, (gaussianReal 0 1) (Ici (lliGaussianLogRadius C q n))) = ∞ :=
  lli_tsum_eq_top_of_eventual_power_lower C lliGaussianTailConstant ((q+1)/2)
    hC lliGaussianTailConstant_pos (by linarith) _ (fun _ => measure_ne_top _ _)
    (lli_gaussian_log_tail_power_lower C q hC hq hq1)
end ProSto.Brownian
