import ProSto.Conditioning.DiscreteConditionalGeneratedSourceTheorem

/-! The previously missing EXTENDED-POSITIVE discrete construction,
ch-conditionnement.tex249–279. The actual atom means and countable formula
are constructed, measurable, and verified on each atom; infinite means and
null atoms use the literal zero-on-null convention. No CE contract is input. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def discretePositiveAtomAverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if μ (B n) = 0 then 0 else (∫⁻ ω in B n, X ω ∂μ) / μ (B n)

def discretePositiveConditionalCandidate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, discretePositiveAtomAverage μ B X n * (B n).indicator (fun _ => 1) ω

theorem discretePositiveConditionalCandidate_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞) :
    Measurable[MeasurableSpace.generateFrom (Set.range B)] (discretePositiveConditionalCandidate μ B X) := by
  refine @Measurable.tsum _ _ _ (MeasurableSpace.generateFrom (Set.range B)) _ _ _ _ _ _ _ _ _ _ _ _
    (fun n => ?_)
  exact measurable_const.mul (measurable_const.indicator
    (MeasurableSpace.measurableSet_generateFrom (show B n ∈ Set.range B from ⟨n,rfl⟩)))

theorem discretePositiveConditionalCandidate_eq_average_on_atom
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞)
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) {n : ℕ} {ω : Ω} (hω : ω ∈ B n) :
    discretePositiveConditionalCandidate μ B X ω = discretePositiveAtomAverage μ B X n := by
  unfold discretePositiveConditionalCandidate
  rw [tsum_eq_single n]
  · simp [hω]
  · intro k hk
    have hn : ω ∉ B k := fun hh => Set.disjoint_left.mp (hD hk) hh hω
    simp [hn]

theorem discretePositiveConditionalCandidate_atom_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (n : ℕ) :
    ∫⁻ ω in B n, discretePositiveConditionalCandidate μ B X ω ∂μ = ∫⁻ ω in B n, X ω ∂μ := by
  by_cases hn : μ (B n) = 0
  · simp [Measure.restrict_eq_zero.mpr hn]
  · calc
      _ = ∫⁻ _ in B n, discretePositiveAtomAverage μ B X n ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hB n)] with ω hω
        exact discretePositiveConditionalCandidate_eq_average_on_atom μ B X hD hω
      _ = (∫⁻ ω in B n, X ω ∂μ) / μ (B n) * μ (B n) := by
        simp only [lintegral_const,Measure.restrict_apply_univ,discretePositiveAtomAverage,ite_eq_right hn]
      _ = _ := ENNReal.div_mul_cancel hn (measure_ne_top _ _)

end ProSto.Conditioning
