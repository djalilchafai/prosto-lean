import ProSto.Poisson.ExponentialFloorIntervalProbability

/-!
# Eventwise factorization of the exponential floor and fractional part

Source: `ch-poisson.tex`, proof of Lemma `geoexp`, item (ii), lines 231–243.
For `Y ~ Exp(rate)`, the text factors
`P(floor Y = n, Y - floor Y ≤ u)` as
`P(floor Y = n) * P(Y - floor Y ≤ u)`. This module computes the two marginal
event probabilities from the exponential density, sums the disjoint unit
intervals for the fractional-part event, and proves this eventwise identity.
It does not state or prove independence for arbitrary measurable sets.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal intervalIntegral

namespace ProSto.Poisson

private theorem exp_density_unit_interval_integral
    (rate : ℝ) (_hrate : 0 < rate) (n : ℕ) :
    ∫ x in (n : ℝ)..((n : ℝ) + 1), rate * Real.exp (-rate * x) =
      Real.exp (-rate * n) * (1 - Real.exp (-rate)) := by
  let F : ℝ → ℝ := fun x => -Real.exp (-rate * x)
  have hderiv (x : ℝ) : HasDerivAt F (rate * Real.exp (-rate * x)) x := by
    have hinner : HasDerivAt (fun y : ℝ => -rate * y) (-rate) x :=
      hasDerivAt_const_mul (x := x) (-rate)
    have hcomp := (Real.hasDerivAt_exp (-rate * x)).neg.comp x hinner
    simpa [F, Function.comp_def, neg_mul, mul_comm, mul_left_comm, mul_assoc] using hcomp
  have hcontinuous : Continuous (fun x : ℝ => rate * Real.exp (-rate * x)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (n : ℝ)) (b := (n : ℝ) + 1)
    (fun x _ => hderiv x)
    (hcontinuous.intervalIntegrable (μ := volume) (n : ℝ) ((n : ℝ) + 1))]
  dsimp [F]
  have hexp_arg : -rate * ((n : ℝ) + 1) = (-rate * (n : ℝ)) + -rate := by ring
  rw [hexp_arg, Real.exp_add]
  ring

private theorem expMeasure_Ico_unit_interval
    (rate : ℝ) (hrate : 0 < rate) (n : ℕ) :
    expMeasure rate (Ico (n : ℝ) ((n : ℝ) + 1)) =
      ENNReal.ofReal (Real.exp (-rate * n) * (1 - Real.exp (-rate))) := by
  let f : ℝ → ℝ := fun x => rate * Real.exp (-rate * x)
  have h_density : expMeasure rate (Ico (n : ℝ) ((n : ℝ) + 1)) =
      ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), exponentialPDF rate x ∂volume := by
    rw [expMeasure, ProbabilityTheory.gammaMeasure,
      withDensity_apply _ measurableSet_Ico]
    simp [ProbabilityTheory.exponentialPDF, ProbabilityTheory.gammaPDF,
      ProbabilityTheory.gammaPDFReal, ProbabilityTheory.exponentialPDFReal]
  have h_pdf :
      (∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), exponentialPDF rate x ∂volume) =
        ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (f x) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ico
    intro x hx
    rw [ProbabilityTheory.exponentialPDF_of_nonneg
      ((Nat.cast_nonneg n).trans hx.1)]
    simp [f]
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1))] f := by
    filter_upwards [] with x
    exact mul_nonneg hrate.le (Real.exp_nonneg _)
  have h_meas : AEStronglyMeasurable f
      (volume.restrict (Ico (n : ℝ) ((n : ℝ) + 1))) := by
    dsimp [f]
    fun_prop
  have h_real_integral :
      (∫ x in Ico (n : ℝ) ((n : ℝ) + 1), f x ∂volume) =
        ENNReal.toReal (∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (f x) ∂volume) := by
    simpa using integral_eq_lintegral_of_nonneg_ae h_nonneg h_meas
  have : IsProbabilityMeasure (expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hlin_ne_top :
      (∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), exponentialPDF rate x ∂volume) ≠ ⊤ := by
    rw [← h_density]
    exact measure_ne_top (expMeasure rate) _
  have h_set_integral :
      ENNReal.ofReal (∫ x in Ico (n : ℝ) ((n : ℝ) + 1), f x ∂volume) =
        ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), exponentialPDF rate x ∂volume := by
    rw [h_real_integral, ← h_pdf, ENNReal.ofReal_toReal hlin_ne_top]
  calc
    expMeasure rate (Ico (n : ℝ) ((n : ℝ) + 1)) =
        ∫⁻ x in Ico (n : ℝ) ((n : ℝ) + 1), exponentialPDF rate x ∂volume := h_density
    _ = ENNReal.ofReal (∫ x in Ico (n : ℝ) ((n : ℝ) + 1), f x ∂volume) := h_set_integral.symm
    _ = ENNReal.ofReal (∫ x in (n : ℝ)..((n : ℝ) + 1), f x) := by
      congr 1
      rw [integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]
    _ = ENNReal.ofReal (Real.exp (-rate * n) * (1 - Real.exp (-rate))) := by
      rw [exp_density_unit_interval_integral rate hrate n]

private theorem floor_eq_iff_Ico_nonneg
    (y : ℝ) (n : ℕ) (hy : 0 ≤ y) :
    Nat.floor y = n ↔ y ∈ Ico (n : ℝ) ((n : ℝ) + 1) := by
  rw [Nat.floor_eq_iff hy]
  simp only [Set.mem_Ico]

private theorem floor_cell_union_fraction_event
    (u : ℝ) (_hu : 0 ≤ u) (hu_one : u < 1) :
    (⋃ n : ℕ, Icc (n : ℝ) ((n : ℝ) + u)) =
      {x : ℝ | 0 ≤ x ∧ x - (Nat.floor x : ℝ) ≤ u} := by
  ext x
  simp only [mem_iUnion, mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hnlo, hnhi⟩
    have hfloor : Nat.floor x = n :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hnlo)).2
        ⟨hnlo, by have := hu_one; linarith⟩
    refine ⟨le_trans (Nat.cast_nonneg n) hnlo, ?_⟩
    rw [hfloor]
    linarith
  · rintro ⟨hx, hfrac⟩
    have nfloor : Nat.floor x = Nat.floor x := rfl
    have hbounds := (Nat.floor_eq_iff hx).1 nfloor
    refine ⟨Nat.floor x, hbounds.1, ?_⟩
    have : x - (Nat.floor x : ℝ) ≤ u := hfrac
    linarith

private theorem floor_cells_pairwise_disjoint
    (u : ℝ) (hu_one : u < 1) :
    Pairwise (fun (n m : ℕ) => Disjoint (Icc (n : ℝ) ((n : ℝ) + u))
      (Icc (m : ℝ) ((m : ℝ) + u))) := by
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with hnm' | hmn'
  · apply disjoint_left.mpr
    intro x hx1 hx2
    have hgap : (n : ℝ) + u < (m : ℝ) := by
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by
        have hnat : n.succ ≤ m := Nat.succ_le_of_lt hnm'
        exact_mod_cast hnat
      linarith
    linarith [hx1.2, hx2.1]
  · apply disjoint_left.mpr
    intro x hx1 hx2
    have hgap : (m : ℝ) + u < (n : ℝ) := by
      have : (m : ℝ) + 1 ≤ (n : ℝ) := by
        have hnat : m.succ ≤ n := Nat.succ_le_of_lt hmn'
        exact_mod_cast hnat
      linarith
    linarith [hx1.1, hx2.2]

private theorem expMeasure_nonnegative_ae (rate : ℝ) :
    ∀ᵐ x ∂expMeasure rate, 0 ≤ x := by
  have hneg : expMeasure rate (Iio 0) = 0 := by
    rw [expMeasure, ProbabilityTheory.gammaMeasure,
      withDensity_apply _ measurableSet_Iio]
    simpa [Set.Iio, ProbabilityTheory.exponentialPDF, ProbabilityTheory.gammaPDF,
      ProbabilityTheory.gammaPDFReal, ProbabilityTheory.exponentialPDFReal] using
      ProbabilityTheory.lintegral_exponentialPDF_of_nonpos (x := 0) (r := rate) le_rfl
  rw [ae_iff]
  simpa [Set.Iio, not_le] using hneg

/-- The fractional-part marginal is computed by summing the disjoint interval
probabilities `[n,n+u]`, as in the geometric-series step of
`ch-poisson.tex:240–243`. -/
theorem exponential_fraction_probability
    (rate : ℝ) (hrate : 0 < rate) (u : ℝ) (hu : 0 ≤ u) (hu_one : u < 1) :
    expMeasure rate {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} =
      ENNReal.ofReal ((1 - Real.exp (-rate * u)) / (1 - Real.exp (-rate))) := by
  let q : ℝ := Real.exp (-rate)
  let c : ℝ := 1 - Real.exp (-rate * u)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp [q]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hc : 0 ≤ c := by
    dsimp [c]
    have : -rate * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate.le) hu
    nlinarith [Real.exp_le_one_iff.mpr this]
  have h_union :
      expMeasure rate {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} =
        expMeasure rate (⋃ n : ℕ, Icc (n : ℝ) ((n : ℝ) + u)) := by
    apply measure_congr
    filter_upwards [expMeasure_nonnegative_ae rate] with x hx
    apply propext
    have hmem : x ∈ (⋃ n : ℕ, Icc (n : ℝ) ((n : ℝ) + u)) ↔
        0 ≤ x ∧ x - (Nat.floor x : ℝ) ≤ u := by
      rw [floor_cell_union_fraction_event u hu hu_one]
      simp
    simpa [hx] using hmem.symm
  have hcell (n : ℕ) :
      expMeasure rate (Icc (n : ℝ) ((n : ℝ) + u)) =
        ENNReal.ofReal (q ^ n * c) := by
    let _ : IsProbabilityMeasure (expMeasure rate) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
    have hjoint := exponential_floor_fraction_probability_formula
      (μ := expMeasure rate) (Y := fun x : ℝ => x) measurable_id
      rate hrate (by simp) n u hu hu_one
    have hevent :
        expMeasure rate {x : ℝ | Nat.floor x = n ∧ x - (Nat.floor x : ℝ) ≤ u} =
          expMeasure rate (Icc (n : ℝ) ((n : ℝ) + u)) := by
      apply measure_congr
      filter_upwards [expMeasure_nonnegative_ae rate] with x hx
      exact propext (floor_fraction_event_iff_interval x u n hx hu hu_one)
    rw [← hevent, hjoint]
    rw [show Real.exp (-rate * (n : ℝ)) = Real.exp (-rate) ^ n by
      rw [← Real.exp_nat_mul]
      congr 1
      ring]
  have hsum : Summable (fun n : ℕ => q ^ n * c) := by
    exact (summable_geometric_of_lt_one hq0 hq1).mul_right c
  have hseries : (∑' n : ℕ, q ^ n * c) = c / (1 - q) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    rw [div_eq_mul_inv]
    ring
  calc
    expMeasure rate {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} =
        expMeasure rate (⋃ n : ℕ, Icc (n : ℝ) ((n : ℝ) + u)) := h_union
    _ = ∑' n : ℕ, expMeasure rate (Icc (n : ℝ) ((n : ℝ) + u)) :=
      measure_iUnion (floor_cells_pairwise_disjoint u hu_one) (fun n => measurableSet_Icc)
    _ = ∑' n : ℕ, ENNReal.ofReal (q ^ n * c) := by simp_rw [hcell]
    _ = ENNReal.ofReal (∑' n : ℕ, q ^ n * c) := by
      symm
      exact ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (pow_nonneg hq0 _) hc) hsum
    _ = ENNReal.ofReal (c / (1 - q)) := by rw [hseries]
    _ = ENNReal.ofReal ((1 - Real.exp (-rate * u)) / (1 - Real.exp (-rate))) := by
      congr 1

/-- The floor marginal in the exponential law, computed on the half-open
unit cell `[n,n+1)`. This is the first marginal calculation used in the
eventwise factorization in `ch-poisson.tex:240–243`. -/
theorem exponential_floor_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate)
    (law_Y : Measure.map Y μ = expMeasure rate) (n : ℕ) :
    μ {ω | Nat.floor (Y ω) = n} =
      ENNReal.ofReal (Real.exp (-rate * n) * (1 - Real.exp (-rate))) := by
  have hY_nonnegative_ae : ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
    rw [ae_iff]
    have hneg : μ {ω | Y ω < 0} = 0 := by
      have hpre : {ω | Y ω < 0} = Y ⁻¹' Iio 0 := by
        ext ω
        simp [Set.mem_Iio]
      rw [hpre, ← Measure.map_apply hY measurableSet_Iio, law_Y]
      have hneg_exp : expMeasure rate (Iio 0) = 0 := by
        rw [expMeasure, ProbabilityTheory.gammaMeasure,
          withDensity_apply _ measurableSet_Iio]
        simpa [Set.Iio, ProbabilityTheory.exponentialPDF,
          ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal,
          ProbabilityTheory.exponentialPDFReal] using
          ProbabilityTheory.lintegral_exponentialPDF_of_nonpos
            (x := 0) (r := rate) le_rfl
      exact hneg_exp
    simpa [Set.mem_ofPred_eq, not_le] using hneg
  have hevent : μ {ω | Nat.floor (Y ω) = n} = μ (Y ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1)) := by
    apply measure_congr
    filter_upwards [hY_nonnegative_ae] with ω hω
    apply propext
    simpa only [Set.mem_preimage] using
      (floor_eq_iff_Ico_nonneg (Y ω) n hω)
  calc
    μ {ω | Nat.floor (Y ω) = n} = μ (Y ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1)) := hevent
    _ = (Measure.map Y μ) (Ico (n : ℝ) ((n : ℝ) + 1)) := by
      rw [Measure.map_apply hY measurableSet_Ico]
    _ = expMeasure rate (Ico (n : ℝ) ((n : ℝ) + 1)) := by rw [law_Y]
    _ = ENNReal.ofReal (Real.exp (-rate * n) * (1 - Real.exp (-rate))) :=
      expMeasure_Ico_unit_interval rate hrate n

/-- The eventwise factorization stated in the proof of `geoexp` (ii),
`ch-poisson.tex:240–243`, on the canonical exponential probability space.
The two marginals are computed above from the density and geometric series.
This is only the displayed family of floor/fraction events; it makes no claim
of independence for arbitrary measurable events. -/
theorem exponential_floor_fraction_event_factorization
    (rate : ℝ) (hrate : 0 < rate) (n : ℕ) (u : ℝ)
    (hu : 0 ≤ u) (hu_one : u < 1) :
    expMeasure rate {x : ℝ | Nat.floor x = n ∧ x - (Nat.floor x : ℝ) ≤ u} =
      expMeasure rate {x : ℝ | Nat.floor x = n} *
        expMeasure rate {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} := by
  let _ : IsProbabilityMeasure (expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hjoint := exponential_floor_fraction_probability_formula
    (μ := expMeasure rate) (Y := fun x : ℝ => x) measurable_id
    rate hrate (by simp) n u hu hu_one
  have hfloor := exponential_floor_probability
    (μ := expMeasure rate) (Y := fun x : ℝ => x) measurable_id
    rate hrate (by simp) n
  have hfrac := exponential_fraction_probability rate hrate u hu hu_one
  rw [hjoint, hfloor, hfrac]
  have hexp_lt : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfloor_nonneg : 0 ≤ Real.exp (-rate * n) * (1 - Real.exp (-rate)) :=
    mul_nonneg (Real.exp_nonneg _) (by linarith)
  rw [← ENNReal.ofReal_mul hfloor_nonneg]
  congr 1
  have hden : 1 - Real.exp (-rate) ≠ 0 := by
    linarith
  field_simp

/-- Transfer the canonical eventwise factorization to any random variable
whose law is `expMeasure rate`. The measurable events used here are exactly
the displayed floor/fraction events from `geoexp` (ii). -/
theorem exponential_floor_fraction_event_factorization_of_law
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate)
    (law_Y : Measure.map Y μ = expMeasure rate)
    (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu_one : u < 1) :
    μ {ω | Nat.floor (Y ω) = n ∧ Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
      μ {ω | Nat.floor (Y ω) = n} *
        μ {ω | Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} := by
  have hfloor_real : Measurable (fun x : ℝ => (Nat.floor x : ℝ)) := by
    exact (measurable_of_countable fun k : ℕ => (k : ℝ)).comp Nat.measurable_floor
  have hfrac_fun : Measurable (fun x : ℝ => x - (Nat.floor x : ℝ)) :=
    measurable_id.sub hfloor_real
  have hfloor_set : MeasurableSet {x : ℝ | Nat.floor x = n} := by
    exact measurableSet_eq_fun Nat.measurable_floor measurable_const
  have hfrac_set : MeasurableSet {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} := by
    exact measurableSet_le hfrac_fun measurable_const
  have hjoint_set :
      MeasurableSet {x : ℝ | Nat.floor x = n ∧ x - (Nat.floor x : ℝ) ≤ u} :=
    hfloor_set.inter hfrac_set
  have hjoint := exponential_floor_fraction_probability_formula
    μ Y hY rate hrate law_Y n u hu hu_one
  have hfloor := exponential_floor_probability μ Y hY rate hrate law_Y n
  have hfrac : μ {ω | Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
      ENNReal.ofReal ((1 - Real.exp (-rate * u)) / (1 - Real.exp (-rate))) := by
    calc
      μ {ω | Y ω - (Nat.floor (Y ω) : ℝ) ≤ u} =
          μ (Y ⁻¹' {x : ℝ | x - (Nat.floor x : ℝ) ≤ u}) := rfl
      _ = (Measure.map Y μ) {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} :=
        (Measure.map_apply hY hfrac_set).symm
      _ = expMeasure rate {x : ℝ | x - (Nat.floor x : ℝ) ≤ u} := by rw [law_Y]
      _ = ENNReal.ofReal ((1 - Real.exp (-rate * u)) / (1 - Real.exp (-rate))) :=
        exponential_fraction_probability rate hrate u hu hu_one
  rw [hjoint, hfloor, hfrac]
  rw [← ENNReal.ofReal_mul (show 0 ≤ Real.exp (-rate * n) *
    (1 - Real.exp (-rate)) from mul_nonneg (Real.exp_nonneg _) (by
      have : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith))]
  congr 1
  have hden : 1 - Real.exp (-rate) ≠ 0 := by
    have : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  field_simp

end ProSto.Poisson
