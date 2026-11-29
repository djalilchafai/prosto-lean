import ProSto.Markov.SourceGaltonWatsonExtinctionProbability
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Distributions.Geometric

/-! Poisson and geometric reproduction laws for the Galton–Watson process of
`ch-markov.tex`: mean, generating function, and extinction probability. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning
open scoped ENNReal NNReal Nat

noncomputable section
namespace ProSto.Markov

local notation "Row" => ℕ → ℕ

/-! ### Poisson reproduction law `P = Poi(λ)` -/

theorem poisson_gwPGF (r : ℝ≥0) (s : ℝ) :
    gwPGF (poissonMeasure r) s = Real.exp (r * (s - 1)) := by
  rw [gwPGF, integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * s)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ] at h
  rw [show (r : ℝ) * (s - 1) = -r + r * s by ring, Real.exp_add, ← h.tsum_eq]
  congr 1; funext n
  rw [smul_eq_mul, mul_pow]; ring

theorem poisson_integrable_and_mean (r : ℝ≥0) :
    Integrable (fun y : ℕ => (y : ℝ)) (poissonMeasure r) ∧
      galtonWatsonOffspringMean (poissonMeasure r) = r := by
  have hs : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n)! * (n : ℝ)) r := by
    have h1 := (hasSum_one_poissonMeasure r).mul_left (r : ℝ)
    rw [mul_one] at h1
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
    convert h1 using 1
    funext n
    rw [Nat.factorial_succ]; push_cast
    field_simp
    ring
  have hint : Integrable (fun y : ℕ => (y : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    simpa [Real.norm_eq_abs] using hs.summable
  refine ⟨hint, ?_⟩
  rw [galtonWatsonOffspringMean, integral_poissonMeasure' hint]
  simp only [smul_eq_mul]
  exact hs.tsum_eq

theorem poisson_standing_hypotheses {r : ℝ≥0} (hr : 0 < r) :
    0 < (poissonMeasure r).real {0} ∧
      (poissonMeasure r).real {0} + (poissonMeasure r).real {1} < 1 := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  refine ⟨by positivity, ?_⟩
  have h := Real.add_one_lt_exp (x := (r : ℝ)) (by exact_mod_cast hr.ne')
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(r : ℝ))
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one,
    Nat.factorial_one]
  nlinarith

/-- Poisson reproduction law `Poi(λ)`, `λ > 0`: `m = λ`, `g(s) = e^{λ(s-1)}`; if
`λ ≤ 1` the population dies out almost surely, and if `λ > 1` the extinction
probability `s_*` is the unique solution in `(0,1)` of `λ = log(s)/(s-1)`. -/
theorem IsGaltonWatsonModel.poisson_extinction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → Row} {r : ℝ≥0} (hr : 0 < r)
    (hM : IsGaltonWatsonModel P (poissonMeasure r) V) :
    galtonWatsonOffspringMean (poissonMeasure r) = r ∧
      (∀ s, gwPGF (poissonMeasure r) s = Real.exp (r * (s - 1))) ∧
      ((r : ℝ) ≤ 1 → ∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤) ∧
      (1 < (r : ℝ) → ∃ s₀ ∈ Ioo (0 : ℝ) 1,
        P.real {ω | gwExtinctionTime V ω < ⊤} = s₀ ∧
        (r : ℝ) = Real.log s₀ / (s₀ - 1) ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, (r : ℝ) = Real.log s / (s - 1) → s = s₀) := by
  obtain ⟨hint, hmean⟩ := poisson_integrable_and_mean r
  obtain ⟨hp0, hp01⟩ := poisson_standing_hypotheses hr
  refine ⟨hmean, poisson_gwPGF r, fun h => ?_, fun h => ?_⟩
  · exact (hM.extinction_of_mean_le_one hint hp01 (hmean ▸ h)).2.2
  · obtain ⟨s₀, hs₀, hfix, hP⟩ := hM.extinction_of_mean_gt_one hint hp0 hp01 (hmean ▸ h)
    -- `g s = s ↔ λ = log s / (s - 1)` on `(0,1)`
    have hequiv : ∀ s ∈ Ioo (0 : ℝ) 1,
        gwPGF (poissonMeasure r) s = s ↔ (r : ℝ) = Real.log s / (s - 1) := by
      intro s hs
      have hs1 : s - 1 ≠ 0 := by linarith [hs.2]
      rw [poisson_gwPGF, eq_div_iff hs1]
      constructor
      · intro h
        have := congrArg Real.log h
        rw [Real.log_exp] at this
        exact this
      · intro h; rw [h, Real.exp_log hs.1]
    refine ⟨s₀, hs₀, hP, (hequiv s₀ hs₀).1 ((hfix s₀ ⟨hs₀.1.le, hs₀.2.le⟩).2 (Or.inl rfl)),
      fun s hs h => ?_⟩
    have := (hfix s ⟨hs.1.le, hs.2.le⟩).1 ((hequiv s hs).2 h)
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 hs.2.ne

/-! ### Geometric reproduction law `P = Geo_ℕ(p) = p ∑ q^n δ_n` -/

theorem geometric_gwPGF {p : unitInterval} (hp : p ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gwPGF (geometricMeasure p) s = p / (1 - (1 - p) * s) := by
  have hq0 : 0 ≤ (1 - (p : ℝ)) := by linarith [p.2.2]
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hqs0 : 0 ≤ (1 - (p : ℝ)) * s := mul_nonneg hq0 hs.1
  have hqs1 : (1 - (p : ℝ)) * s < 1 := by nlinarith [hs.2, hs.1]
  rw [gwPGF, integral_geometricMeasure hp]
  have : (fun n : ℕ => ((1 - (p : ℝ)) ^ n * p) • s ^ n) =
      fun n => (p : ℝ) * ((1 - (p : ℝ)) * s) ^ n := by
    funext n; rw [smul_eq_mul, mul_pow]; ring
  rw [this, tsum_mul_left, tsum_geometric_of_lt_one hqs0 hqs1, div_eq_mul_inv]

theorem geometric_integrable_and_mean {p : unitInterval} (hp : p ≠ 0) :
    Integrable (fun y : ℕ => (y : ℝ)) (geometricMeasure p) ∧
      galtonWatsonOffspringMean (geometricMeasure p) = (1 - p) / p := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hq : ‖(1 - (p : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [p.2.2])]; linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left (p : ℝ)
  have heq : (fun n : ℕ => (p : ℝ) * ((n : ℝ) * (1 - (p : ℝ)) ^ n)) =
      fun n : ℕ => (1 - (p : ℝ)) ^ n * p * (n : ℝ) := by funext n; ring
  rw [heq] at hs
  have hint : Integrable (fun y : ℕ => (y : ℝ)) (geometricMeasure p) := by
    rw [integrable_geometricMeasure_iff hp]
    simpa [Real.norm_eq_abs] using hs.summable
  refine ⟨hint, ?_⟩
  rw [galtonWatsonOffspringMean, integral_geometricMeasure' hp hint]
  simp only [smul_eq_mul]
  rw [hs.tsum_eq, show (1 : ℝ) - (1 - p) = p by ring]
  field_simp

theorem geometric_standing_hypotheses {p : unitInterval} (hp : p ≠ 0) (hp1 : p ≠ 1) :
    0 < (geometricMeasure p).real {0} ∧
      (geometricMeasure p).real {0} + (geometricMeasure p).real {1} < 1 := by
  rw [geometricMeasure_real_singleton hp, geometricMeasure_real_singleton hp]
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hp1' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h => hp1 (Subtype.ext h))
  simp only [pow_zero, one_mul, pow_one]
  constructor
  · exact hp0
  · nlinarith

/-- Geometric reproduction law `Geo_ℕ(p)`, `0 < p < 1`, `q = 1 - p`: `m = q/p`,
`g(s) = p/(1-qs)`; if `p ≥ 1/2` the population dies out almost surely, and if
`p < 1/2` the extinction probability is the unique solution in `(0,1)` of
`q s² - s + p = 0`, namely `s_* = p/q`. -/
theorem IsGaltonWatsonModel.geometric_extinction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V : ℕ → Ω → Row} {p : unitInterval}
    (hp : p ≠ 0) (hp1 : p ≠ 1) (hM : IsGaltonWatsonModel P (geometricMeasure p) V) :
    galtonWatsonOffspringMean (geometricMeasure p) = (1 - p) / p ∧
      (∀ s ∈ Icc (0 : ℝ) 1, gwPGF (geometricMeasure p) s = p / (1 - (1 - p) * s)) ∧
      (1 / 2 ≤ (p : ℝ) → ∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤) ∧
      ((p : ℝ) < 1 / 2 →
        P.real {ω | gwExtinctionTime V ω < ⊤} = p / (1 - p) ∧
        (p : ℝ) / (1 - p) ∈ Ioo (0 : ℝ) 1 ∧
        (1 - (p : ℝ)) * (p / (1 - p)) ^ 2 - p / (1 - p) + p = 0 ∧
        ∀ s ∈ Ioo (0 : ℝ) 1, (1 - (p : ℝ)) * s ^ 2 - s + p = 0 → s = p / (1 - p)) := by
  obtain ⟨hint, hmean⟩ := geometric_integrable_and_mean hp
  obtain ⟨hp0', hp01⟩ := geometric_standing_hypotheses hp hp1
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h => hp (Subtype.ext h.symm))
  have hp1' : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h => hp1 (Subtype.ext h))
  have hq0 : 0 < 1 - (p : ℝ) := by linarith
  refine ⟨hmean, fun s hs => geometric_gwPGF hp hs, fun h => ?_, fun h => ?_⟩
  · refine (hM.extinction_of_mean_le_one hint hp01 ?_).2.2
    rw [hmean, div_le_one hp0]; linarith
  · have hm : 1 < galtonWatsonOffspringMean (geometricMeasure p) := by
      rw [hmean, one_lt_div hp0]; linarith
    obtain ⟨s₀, hs₀, hfix, hP⟩ := hM.extinction_of_mean_gt_one hint hp0' hp01 hm
    have hroot : (1 - (p : ℝ)) * (p / (1 - p)) ^ 2 - p / (1 - p) + p = 0 := by
      field_simp; ring
    have hmem : (p : ℝ) / (1 - p) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hp0 hq0, by rw [div_lt_one hq0]; linarith⟩
    -- roots of `q s² - s + p` are `1` and `p/q`
    have hquad : ∀ s ∈ Ioo (0 : ℝ) 1, (1 - (p : ℝ)) * s ^ 2 - s + p = 0 → s = p / (1 - p) := by
      intro s hs h0
      have hfac : (s - 1) * ((1 - (p : ℝ)) * s - p) = 0 := by linear_combination h0
      rcases mul_eq_zero.1 hfac with h1 | h1
      · exact absurd (by linarith : s = 1) hs.2.ne
      · rw [eq_div_iff hq0.ne']; linarith
    -- `p/q` is a fixed point of `g` in `(0,1)`, hence equals `s₀`
    have hfixpq : gwPGF (geometricMeasure p) (p / (1 - p)) = p / (1 - p) := by
      rw [geometric_gwPGF hp ⟨hmem.1.le, hmem.2.le⟩]
      have : 1 - (1 - (p : ℝ)) * (p / (1 - p)) = 1 - p := by field_simp
      rw [this]
    have hs₀eq : (p : ℝ) / (1 - p) = s₀ := by
      rcases (hfix _ ⟨hmem.1.le, hmem.2.le⟩).1 hfixpq with h1 | h1
      · exact h1
      · exact absurd h1 hmem.2.ne
    exact ⟨hP.trans hs₀eq.symm, hmem, hroot, hquad⟩

end ProSto.Markov
