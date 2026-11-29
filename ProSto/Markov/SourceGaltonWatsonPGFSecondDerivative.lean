import ProSto.Markov.SourceGaltonWatsonGeneratingFunction
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! Second derivative of the Galton–Watson generating function (`ch-markov.tex`,
"Probabilité d'extinction"): `g''(s) = ∑_{z ≥ 0} (z+2)(z+1) s^z p_{z+2} ≥ 0`
on `[0,1)`, the source's reason for the convexity of `g`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning

noncomputable section
namespace ProSto.Markov

/-- Termwise differentiation of `∑ aₙ xⁿ` on `(-1,1)` for coefficients with
`|aₙ| ≤ n+1`, with the derivative written as `∑ a_{n+1} (n+1) yⁿ`. -/
theorem gw_series_hasDerivAt (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ (n : ℝ) + 1) {y : ℝ}
    (hy : |y| < 1) :
    HasDerivAt (fun x => ∑' n, a n * x ^ n) (∑' n, a (n + 1) * ((n : ℝ) + 1) * y ^ n) y := by
  set r := (|y| + 1) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by linarith
  have hyr : |y| < r := by linarith
  have hrn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one 0 hrn
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
    convert (h2.add (h1.mul_left 2)).add h0 using 1
    funext n; ring
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 2 * r ^ n / r
  have hu : Summable u := hsum.div_const r
  have hbound : ∀ n (x : ℝ), x ∈ Ioo (-r) r → ‖a n * ((n : ℝ) * x ^ (n - 1))‖ ≤ u n := by
    intro n x hx
    have hx' : |x| ≤ r := (abs_lt.2 hx).le
    rcases n with _ | n
    · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, norm_zero, u]; positivity
    · rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        Nat.add_sub_cancel, Nat.abs_cast]
      have h1 : |a (n + 1)| ≤ ((n + 1 : ℕ) : ℝ) + 1 := ha (n + 1)
      have h2 : |x| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg x) hx' n
      have h3 : |a (n + 1)| * (((n + 1 : ℕ) : ℝ) * |x| ^ n) ≤
          (((n + 1 : ℕ) : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * r ^ n) := by
        gcongr
      refine h3.trans ?_
      have hu1 : u (n + 1) = (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ n := by
        simp only [u]; rw [pow_succ]; field_simp; ring
      rw [hu1]
      have := pow_nonneg hr0.le n
      push_cast
      nlinarith
  have hderiv := hasDerivAt_tsum_of_isPreconnected (u := u) (t := Ioo (-r) r) (y₀ := 0)
    (g := fun n x => a n * x ^ n) (g' := fun n x => a n * ((n : ℝ) * x ^ (n - 1)))
    hu isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => (hasDerivAt_pow n x).const_mul (a n)) hbound ⟨by linarith, hr0⟩
    ((hasSum_single 0 fun n hn => by simp [zero_pow hn]).summable)
    ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hyr⟩
  have hsy : Summable fun n => a n * ((n : ℝ) * y ^ (n - 1)) :=
    Summable.of_norm_bounded hu fun n =>
      hbound n y ⟨by linarith [neg_abs_le y], lt_of_le_of_lt (le_abs_self y) hyr⟩
  convert hderiv using 1
  rw [hsy.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  congr 1; funext n; ring

variable (μ : Measure ℕ) [IsProbabilityMeasure μ]

theorem gwPGF_eq_series_of_abs_le {s : ℝ} (hs : |s| ≤ 1) :
    gwPGF μ s = ∑' z : ℕ, μ.real {z} * s ^ z := by
  have hint : Integrable (fun y : ℕ => s ^ y) μ :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg s) hs)
  rw [gwPGF, integral_countable hint]
  simp [smul_eq_mul]

/-- Source formula `g''(s) = ∑_{z ≥ 0} (z+2)(z+1) s^z p_{z+2} ≥ 0` for `s ∈ [0,1)`,
together with `g'(s) = ∑_{z ≥ 0} (z+1) s^z p_{z+1}`. -/
theorem gwPGF_second_derivative {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (gwPGF μ) (∑' z : ℕ, ((z : ℝ) + 1) * s ^ z * μ.real {z + 1}) s ∧
      HasDerivAt (deriv (gwPGF μ))
        (∑' z : ℕ, ((z : ℝ) + 2) * ((z : ℝ) + 1) * s ^ z * μ.real {z + 2}) s ∧
      0 ≤ ∑' z : ℕ, ((z : ℝ) + 2) * ((z : ℝ) + 1) * s ^ z * μ.real {z + 2} := by
  have hp : ∀ n : ℕ, |μ.real {n}| ≤ (n : ℝ) + 1 := fun n => by
    rw [abs_of_nonneg measureReal_nonneg]
    linarith [measureReal_le_one (μ := μ) (s := {n}), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hb : ∀ n : ℕ, |μ.real {n + 1} * ((n : ℝ) + 1)| ≤ (n : ℝ) + 1 := fun n => by
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (by positivity)]
    have := measureReal_le_one (μ := μ) (s := {n + 1})
    nlinarith
  have hnhds : Ioo (-1 : ℝ) 1 ∈ 𝓝 s := Ioo_mem_nhds (by linarith [hs.1]) hs.2
  have heq : ∀ x ∈ Ioo (-1 : ℝ) 1, gwPGF μ x = ∑' n : ℕ, μ.real {n} * x ^ n := fun x hx =>
    gwPGF_eq_series_of_abs_le μ (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  have hd1 : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (gwPGF μ)
      (∑' n : ℕ, μ.real {n + 1} * ((n : ℝ) + 1) * x ^ n) x := by
    intro x hx
    have h := gw_series_hasDerivAt (fun n => μ.real {n}) hp (abs_lt.2 hx)
    exact h.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) heq)
  have hderiv_eq : ∀ x ∈ Ioo (-1 : ℝ) 1,
      deriv (gwPGF μ) x = ∑' n : ℕ, (μ.real {n + 1} * ((n : ℝ) + 1)) * x ^ n :=
    fun x hx => (hd1 x hx).deriv
  have hd2 := gw_series_hasDerivAt (fun n => μ.real {n + 1} * ((n : ℝ) + 1)) hb
    (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩)
  have hd2' := hd2.congr_of_eventuallyEq (eventually_of_mem hnhds hderiv_eq)
  refine ⟨?_, ?_, ?_⟩
  · convert hd1 s ⟨by linarith [hs.1], hs.2⟩ using 1
    congr 1; funext n; ring
  · convert hd2' using 1
    congr 1; funext n; push_cast; ring
  · exact tsum_nonneg fun z => by
      have := pow_nonneg hs.1 z
      have := measureReal_nonneg (μ := μ) (s := {z + 2})
      positivity

end ProSto.Markov
