import ProSto.Appendices.SourceCountableProbabilityMeasures

/-!
# Pointwise convergence can lose all probability mass

This is the explicit example in `ch-appendices.tex:122–125`: uniform laws on
`{1, …, n}` have every fixed singleton mass tending to zero, while the zero
limit is not a probability law.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace ProSto.Appendices

/-- The source's uniform mass on the first `n+1` positive integers. -/
def sourceEscapingMass (n : ℕ) (x : ℕ) : ℝ :=
  if x ∈ Finset.Icc 1 (n + 1) then 1 / (n + 1 : ℝ) else 0

theorem sourceEscapingMass_nonneg (n x : ℕ) : 0 ≤ sourceEscapingMass n x := by
  unfold sourceEscapingMass
  split_ifs with hx
  · positivity
  · norm_num

theorem sourceEscapingMass_hasSum (n : ℕ) : HasSum (sourceEscapingMass n) 1 := by
  have hzero (x : ℕ) (hx : x ∉ Finset.Icc 1 (n + 1)) : sourceEscapingMass n x = 0 := by
    simp [sourceEscapingMass, hx]
  have htsum : (∑' x, sourceEscapingMass n x) =
      ∑ x ∈ Finset.Icc 1 (n + 1), sourceEscapingMass n x := tsum_eq_sum hzero
  have hcard : (Finset.Icc 1 (n + 1)).card = n + 1 := by
    rw [Nat.card_Icc]
    omega
  have hsum : (∑ x ∈ Finset.Icc 1 (n + 1), sourceEscapingMass n x) = 1 := by
    have hfinite : (∑ x ∈ Finset.Icc 1 (n + 1), sourceEscapingMass n x) =
        (Finset.Icc 1 (n + 1)).card • (1 / (n + 1 : ℝ)) := by
      calc
        _ = ∑ x ∈ Finset.Icc 1 (n + 1), 1 / (n + 1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [sourceEscapingMass, hx]
        _ = _ := by simp
    rw [hfinite, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  have hfin : Function.HasFiniteSupport (sourceEscapingMass n) :=
    (Finset.finite_toSet (Finset.Icc 1 (n + 1))).subset fun x hx => by
      by_contra hxS
      have hz : sourceEscapingMass n x = 0 := hzero x hxS
      exact (Function.mem_support.mp hx) hz
  exact (summable_of_hasFiniteSupport hfin).hasSum_iff.mpr (by rw [htsum, hsum])

/-- The original probability measures from the source's escape-to-infinity example. -/
def sourceEscapingLaw (n : ℕ) : Measure ℕ :=
  countableProbabilityMeasure (sourceEscapingMass n)

theorem sourceEscapingLaw_isProbability (n : ℕ) :
    IsProbabilityMeasure (sourceEscapingLaw n) :=
  countableProbabilityMeasure_isProbability (sourceEscapingMass n)
    (sourceEscapingMass_nonneg n) (sourceEscapingMass_hasSum n)

theorem sourceProbabilityMass_countableProbabilityMeasure
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ℕ) :
    sourceProbabilityMass (countableProbabilityMeasure f) x = f x := by
  unfold sourceProbabilityMass countableProbabilityMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
  rw [tsum_eq_single x]
  · simp [ENNReal.toReal_ofReal (hf x)]
  · intro y hy
    simp [hy]

theorem sourceEscapingLaw_has_mass (n x : ℕ) :
    sourceProbabilityMass (sourceEscapingLaw n) x = sourceEscapingMass n x := by
  exact sourceProbabilityMass_countableProbabilityMeasure (sourceEscapingMass n)
    (sourceEscapingMass_nonneg n) x

/-- For every fixed state, the source example's singleton probabilities tend
to zero. -/
theorem sourceEscapingLaw_pointwise_zero (x : ℕ) :
    Tendsto (fun n => sourceProbabilityMass (sourceEscapingLaw n) x) atTop (𝓝 0) := by
  rw [show (fun n => sourceProbabilityMass (sourceEscapingLaw n) x) =
    fun n => sourceEscapingMass n x by funext n; exact sourceEscapingLaw_has_mass n x]
  by_cases hx : x = 0
  · simp [sourceEscapingMass, hx]
  · have hxpos : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr hx
    have hden : Tendsto (fun n : ℕ => (n + 1 : ℕ)) atTop atTop := by
      simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat 1
    have hinv : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) := by
      have heq : (fun n : ℕ => 1 / (n + 1 : ℝ)) =
          fun n => 1 / ((n + 1 : ℕ) : ℝ) := by
        funext n
        simp [Nat.cast_add]
      rw [heq]
      exact hinv.comp hden
    apply hlim.congr'
    filter_upwards [Filter.eventually_ge_atTop x] with n hn
    have hmem : x ∈ Finset.Icc 1 (n + 1) :=
      Finset.mem_Icc.mpr ⟨hxpos, by omega⟩
    simp [sourceEscapingMass, hmem]

/-- The pointwise zero limit cannot be the mass function of a probability
measure, since a probability measure's singleton masses sum to one. -/
theorem sourceEscapingPointwiseLimit_not_probability :
    ¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      ∀ x, sourceProbabilityMass μ x = 0 := by
  rintro ⟨μ, hμ, hzero⟩
  letI := hμ
  have hsum := sourceProbabilityMass_hasSum μ
  have hzeroSum : (∑' x, sourceProbabilityMass μ x) = 0 := by
    calc
      _ = ∑' x, (0 : ℝ) := tsum_congr fun x => hzero x
      _ = 0 := tsum_zero
  rw [hsum.tsum_eq] at hzeroSum
  norm_num at hzeroSum

/-- The pointwise limit of the source example cannot itself be a probability
law. -/
theorem sourceEscapingLaw_has_no_probability_pointwise_limit :
    ¬ ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      ∀ x, Tendsto (fun n => sourceProbabilityMass (sourceEscapingLaw n) x)
        atTop (𝓝 (sourceProbabilityMass μ x)) := by
  rintro ⟨μ, hμ, hlim⟩
  apply sourceEscapingPointwiseLimit_not_probability
  refine ⟨μ, hμ, ?_⟩
  intro x
  exact tendsto_nhds_unique (hlim x) (sourceEscapingLaw_pointwise_zero x)

end ProSto.Appendices
