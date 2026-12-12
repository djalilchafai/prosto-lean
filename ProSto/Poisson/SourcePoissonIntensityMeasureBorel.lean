import ProSto.Poisson.SourcePoissonIntervalConditionalUniform

/-!
# Intensity measure `λ × Lebesgue` on Borel sets (`ch-poisson.tex` 945–946), repair

Remark `PPP`: «La mesure `λ×Lebesgue` sur `ℝ_+` est la mesure d'intensité de ce processus
ponctuel». For the Poisson process built on iid `Exp(λ)` waits and every Borel set `A ⊆ ℝ_+`
(bounded or not), `𝔼 #{k ≥ 1 : T_k ∈ A} = λ·Leb(A)`, the count taken in `ℕ ∪ {∞}` (`encard`),
so infinite counts are not truncated. Proof: `#{k ≥ 1 : T_k ∈ A} = ∑_{k≥1} 1_A(T_k)`, monotone
convergence, `T_k ∼ Gamma(k,λ)`, and `∑_{k≥1}` of the Gamma densities equals `λ` on `ℝ_+`.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `∑_{k ≥ 0} Gamma(k+1,λ)` density at `x ≥ 0` is `λ`. -/
theorem sourceGamma_density_series (rate x : ℝ) (hr : 0 < rate) (hx : 0 ≤ x) :
    ∑' k : ℕ, ENNReal.ofReal (gammaPDFReal ((k : ℝ) + 1) rate x) = ENNReal.ofReal rate := by
  have hterm : ∀ k : ℕ, gammaPDFReal ((k : ℝ) + 1) rate x =
      rate * Real.exp (-(rate * x)) * ((rate * x) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [gammaPDFReal, ite_eq_left_iff.mpr (fun h => absurd hx h), add_sub_cancel_right,
      Real.rpow_natCast, Real.Gamma_nat_eq_factorial,
      show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [pow_succ, mul_pow]
    field_simp
  have hs : HasSum (fun k : ℕ => gammaPDFReal ((k : ℝ) + 1) rate x) rate := by
    have hexp := NormedSpace.expSeries_div_hasSum_exp (rate * x)
    rw [← Real.exp_eq_exp_ℝ] at hexp
    have h2 := hexp.mul_left (rate * Real.exp (-(rate * x)))
    simp_rw [hterm]
    convert h2 using 1
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by rw [hterm k]; positivity) hs.summable,
    hs.tsum_eq]


/-- `∑_{k≥0} Gamma(k+1,λ)(A) = λ·Leb(A)` for measurable `A ⊆ ℝ_+`. -/
theorem sourceGamma_sum_eq_lebesgue (rate : ℝ) (hr : 0 < rate) (A : Set ℝ) (hA : MeasurableSet A)
    (hA0 : A ⊆ Ici 0) :
    ∑' k : ℕ, gammaMeasure ((k : ℝ) + 1) rate A = ENNReal.ofReal rate * volume A := by
  simp_rw [gammaMeasure, withDensity_apply _ hA, gammaPDF]
  rw [← lintegral_tsum (fun k => (measurable_gammaPDFReal _ _).ennreal_ofReal.aemeasurable),
    ← setLIntegral_const]
  refine setLIntegral_congr_fun hA (fun x hx => ?_)
  exact sourceGamma_density_series rate x hr (hA0 hx)

/-- `ch-poisson.tex` 945–946, «la mesure `λ × Lebesgue` sur `ℝ_+` est la mesure d'intensité»:
for every Borel set `A ⊆ ℝ_+` (bounded or not), the expected number of tops in `A`, counted in
`ℕ ∪ {∞}` (no truncation), is `𝔼 #{k ≥ 1 : T_k ∈ A} = λ·Leb(A)`. -/
theorem source_pps_intensity_measure_borel (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (A : Set ℝ) (hA : MeasurableSet A) (hA0 : A ⊆ Ici 0) :
    ∫⁻ ω, ((sourcePoissonTops (fun i => E i ω) A).encard : ℝ≥0∞) ∂P =
      ENNReal.ofReal rate * volume A := by
  classical
  have hT : ∀ k, Measurable (fun ω => sourcePoissonArrival (fun i => E i ω) k) := fun k =>
    (measurable_sourcePoissonArrival k).comp (measurable_pi_iff.mpr hE)
  have hcount : ∀ ω, ((sourcePoissonTops (fun i => E i ω) A).encard : ℝ≥0∞) =
      ∑' j : ℕ, A.indicator 1 (sourcePoissonArrival (fun i => E i ω) (j + 1)) := by
    intro ω
    rw [← ENNReal.tsum_set_one (sourcePoissonTops (fun i => E i ω) A)]
    set S := sourcePoissonTops (fun i => E i ω) A with hS
    have hsub : ∑' _ : S, (1 : ℝ≥0∞) = ∑' k : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) k :=
      tsum_subtype S (fun _ => (1 : ℝ≥0∞))
    rw [hsub, tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : S.indicator (fun _ => (1 : ℝ≥0∞)) 0 = 0 :=
      Set.indicator_of_notMem (by simp [hS, sourcePoissonTops]) _
    rw [h0, zero_add]
    refine tsum_congr fun j => ?_
    have hmem : (j + 1 ∈ S) ↔ sourcePoissonArrival (fun i => E i ω) (j + 1) ∈ A := by
      simp [hS, sourcePoissonTops]
    simp only [Set.indicator_apply, hmem, Pi.one_apply]
  simp_rw [hcount]
  have hm : ∀ j : ℕ, AEMeasurable (fun ω => A.indicator (1 : ℝ → ℝ≥0∞)
      (sourcePoissonArrival (fun i => E i ω) (j + 1))) P :=
    fun j => ((measurable_one.indicator hA).comp (hT (j + 1))).aemeasurable
  rw [lintegral_tsum hm]
  have hk : ∀ j : ℕ, ∫⁻ ω, A.indicator 1 (sourcePoissonArrival (fun i => E i ω) (j + 1)) ∂P =
      gammaMeasure ((j : ℝ) + 1) rate A := by
    intro j
    rw [← (sourcePoisson_arrival_gamma_law P E rate hr hlaw hind j).map_eq,
      ← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (hT (j + 1))]
  simp_rw [hk]
  exact sourceGamma_sum_eq_lebesgue rate hr A hA hA0

end ProSto.Poisson
