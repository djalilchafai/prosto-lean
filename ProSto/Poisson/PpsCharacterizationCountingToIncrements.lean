import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw

/-! Full literal source `pps-carac` (i) ⇒ (ii), transported from the
actual iid counting construction to the given arbitrary process N. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_source_counting_implies_poisson_increments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hI : PpsSourceCounting P N rate) :
    PpsSourcePoissonIncrements P N rate := by
  obtain ⟨E, hE, hlaw, hind, hrep⟩ := hI
  constructor
  · intro n time hnonneg hgrid
    let u : Fin (n+1) → ℝ≥0 := fun i => ⟨time i, hnonneg i⟩
    have hm : Monotone time := Fin.monotone_iff_le_succ.mpr hgrid
    have hmu : Monotone u := fun i j hij => by exact_mod_cast hm hij
    have h := pps_counting_increment_families_independent P E hE rate hr hlaw hind n u hmu
    apply h.congr
    intro i
    filter_upwards [hrep] with ω hω
    simp only [hω _ (hnonneg i.succ), hω _ (hnonneg i.castSucc)]
    rfl
  · intro s t hs hst
    let sN : ℝ≥0 := ⟨s, hs⟩
    let tN : ℝ≥0 := ⟨t, hs.trans hst⟩
    have hstN : sN ≤ tN := by exact_mod_cast hst
    have hc : HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t -
        sourcePoissonCount (fun i => E i ω) s)
        (poissonMeasure (Real.toNNReal (rate*(t-s)))) P :=
      pps_counting_increment_poisson_law P E hE rate hr hlaw hind sN tN hstN
    apply hc.congr
    filter_upwards [hrep] with ω hω
    rw [hω t (hs.trans hst), hω s hs]

end ProSto.Poisson
