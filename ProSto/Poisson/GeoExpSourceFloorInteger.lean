import ProSto.Poisson.ExponentialFloorFractionIndependence

/-! The natural-number floor representation in the density calculation is
identified AE with the usual integer floor on every original exponential
variable. Negative exceptional values require no extra premise. -/
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

theorem geoexp_floor_nonnegative_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y) (rate : ℝ)
    (hlaw : P.map Y = expMeasure rate) : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
  have hz : expMeasure rate (Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    simpa [Set.Iio, exponentialPDF, gammaPDF, gammaPDFReal, exponentialPDFReal] using
      lintegral_exponentialPDF_of_nonpos (x := 0) (r := rate) le_rfl
  have he : ∀ᵐ x ∂expMeasure rate, 0 ≤ x := by
    rw [ae_iff]
    simpa only [Set.Iio, not_le] using hz
  have hm : ∀ᵐ x ∂P.map Y, 0 ≤ x := by rw [hlaw]; exact he
  exact ae_of_ae_map hY.aemeasurable hm

theorem geoexp_integer_floor_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate) (hlaw : P.map Y = expMeasure rate) :
    (fun ω => Int.floor (Y ω)) ⟂ᵢ[P] (fun ω => Y ω - (Int.floor (Y ω) : ℝ)) := by
  have hn := geoexp_floor_nonnegative_ae P Y hY rate hlaw
  have hh := (floor_fraction_independent_of_exp_law P Y hY rate hrate hlaw).comp
    (measurable_of_countable (fun n : ℕ => (n : ℤ))) measurable_id
  apply hh.congr
  · filter_upwards [hn] with ω hω
    exact Int.natCast_floor_eq_floor hω
  · filter_upwards [hn] with ω hω
    dsimp only [Function.comp_def, id_eq]
    rw [natCast_floor_eq_intCast_floor hω]

theorem geoexp_integer_floor_positive_geometric {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hY : Measurable Y)
    (rate : ℝ) (hrate : 0 < rate) (hlaw : P.map Y = expMeasure rate) :
    P.map (fun ω => Int.floor (Y ω) + 1) =
      ((geometricMeasure (exponentialFloorGeometricParameter rate hrate)).map Nat.succ).map
        (fun n : ℕ => (n : ℤ)) := by
  rw [← one_add_floor_law_geometric_of_exp_law P Y hY rate hrate hlaw,
    Measure.map_map (measurable_of_countable _) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [geoexp_floor_nonnegative_ae P Y hY rate hlaw] with ω hω
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  rw [Int.natCast_floor_eq_floor hω]

theorem geoexp_floor_parameter_eq (rate : ℝ) (hrate : 0 < rate) :
    (exponentialFloorGeometricParameter rate hrate : ℝ) = 1 - Real.exp (-rate) := rfl

end ProSto.Poisson
