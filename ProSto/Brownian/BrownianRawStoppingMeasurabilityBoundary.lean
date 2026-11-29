import ProSto.Brownian.SourceBrownianStoppedPath
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Analysis.Real.Cardinality

/-! Kernel-checked boundary for the raw stopped-coordinate measurability step
in `strong:markov:bm`. A probability space has a Borel null component. Every
fixed-time coordinate is adapted and paths are almost surely continuous, but
sampling the diagonal at an everywhere finite stopping time reveals a
non-Borel set. This isolates the failed auxiliary regularity inference;
it does not claim that the zero process below is a nondegenerate Brownian
motion. Adjoining the same null component to a Brownian probability space
preserves its laws and gives the corresponding Brownian obstruction. -/
open MeasureTheory ProbabilityTheory Set Cardinal
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian.RawStoppingBoundary

theorem exists_nonmeasurable_nnreal : ∃ H : Set ℝ≥0, ¬MeasurableSet H := by
  classical
  by_contra hn
  have hall : ∀ H : Set ℝ≥0, MeasurableSet H := by simpa using hn
  obtain ⟨G, hGc, hG⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ≥0)
  have hbound : Cardinal.mk {H : Set ℝ≥0 | MeasurableSet H} ≤ 𝔠 := by
    rw [hG]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      (hGc.le_aleph0.trans Cardinal.aleph0_le_continuum)
  have hallcard : Cardinal.mk (Set ℝ≥0) ≤ Cardinal.mk {H : Set ℝ≥0 | MeasurableSet H} :=
    Cardinal.mk_le_of_injective (f := fun H => (⟨H, hall H⟩ : {H : Set ℝ≥0 | MeasurableSet H}))
      (fun _ _ h => congrArg Subtype.val h)
  have hcard : Cardinal.mk ℝ≥0 = 𝔠 := Cardinal.mk_Ici_real 0
  have hh := hallcard.trans hbound
  rw [Cardinal.mk_set, ← hcard] at hh
  exact (not_le_of_gt (Cardinal.cantor (Cardinal.mk ℝ≥0))) hh

abbrev Sample := Unit ⊕ ℝ≥0
def P : Measure Sample := Measure.dirac (Sum.inl ())
def F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample) :=
  Filtration.const ℝ≥0 inferInstance le_rfl

def process (H : Set ℝ≥0) (t : ℝ≥0) : Sample → ℝ :=
  by
    classical
    exact Sum.elim (fun _ => 0) (fun x => if x=t ∧ x∈H then 1 else 0)

def stop : Sample → ℝ≥0∞ := Sum.elim (fun _ => 0) (fun x => (x : ℝ≥0∞))

theorem process_adapted (H : Set ℝ≥0) : ∀ t, Measurable[F t] (process H t) := by
  classical
  intro t
  have hr : Measurable (fun x : ℝ≥0 => if x=t ∧ x∈H then (1 : ℝ) else 0) := by
    by_cases ht : t ∈ H
    · have he : (fun x : ℝ≥0 => if x=t ∧ x∈H then (1 : ℝ) else 0) =
          ({t} : Set ℝ≥0).indicator (fun _ => (1 : ℝ)) := by
        funext x
        by_cases hx : x=t <;> simp [hx, ht, Set.indicator]
      rw [he]
      exact measurable_const.indicator (measurableSet_singleton t)
    · have he : (fun x : ℝ≥0 => if x=t ∧ x∈H then (1 : ℝ) else 0) = fun _ => 0 := by
        funext x
        by_cases hx : x=t <;> simp [hx, ht]
      rw [he]
      exact measurable_const
  exact measurable_const.sumElim hr

theorem process_continuous_ae (H : Set ℝ≥0) :
    ∀ᵐ ω ∂P, Continuous (fun t => process H t ω) := by
  have hp : MeasurableSet {ω : Sample | ω=Sum.inl ()} := by
    apply measurableSet_sum_iff.mpr
    constructor
    · have he : (Sum.inl ⁻¹' {ω : Sample | ω=Sum.inl ()}) = Set.univ := by
        ext x
        cases x
        simp
      rw [he]
      exact MeasurableSet.univ
    · have he : (Sum.inr ⁻¹' {ω : Sample | ω=Sum.inl ()}) = ∅ := by
        ext x
        simp
      rw [he]
      exact MeasurableSet.empty
  have hpoint : ∀ᵐ ω ∂P, ω=Sum.inl () := (ae_dirac_iff hp).mpr rfl
  filter_upwards [hpoint] with ω hω
  subst ω
  exact continuous_const

theorem stop_isStoppingTime : IsStoppingTime F stop := by
  have hm : Measurable stop := measurable_const.sumElim measurable_coe_nnreal_ennreal
  intro t
  change MeasurableSet {ω | stop ω ≤ (t : ℝ≥0∞)}
  exact measurableSet_le hm measurable_const

theorem stop_finite (ω : Sample) : stop ω < ∞ := by
  cases ω <;> simp [stop]

theorem stopped_value_nonmeasurable (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬Measurable (sourceBrownianStoppedValue (process H) stop) := by
  intro hm
  have hr := hm.comp (measurable_inr : Measurable (Sum.inr : ℝ≥0 → Sample))
  have he : (sourceBrownianStoppedValue (process H) stop ∘ Sum.inr) ⁻¹' {1} = H := by
    ext x
    by_cases hx : x ∈ H <;>
      simp [sourceBrownianStoppedValue, sourceBrownianStoppedFuture, stop, process, add_zero, hx]
  exact hH (he ▸ ((measurableSet_singleton (1 : ℝ)).preimage hr))

theorem raw_stopping_measurability_fails :
    ∃ H : Set ℝ≥0, (∀ t, Measurable[F t] (process H t)) ∧
      (∀ᵐ ω ∂P, Continuous (fun t => process H t ω)) ∧
      IsStoppingTime F stop ∧ (∀ ω, stop ω < ∞) ∧
      ¬Measurable (sourceBrownianStoppedValue (process H) stop) := by
  obtain ⟨H, hH⟩ := exists_nonmeasurable_nnreal
  exact ⟨H, process_adapted H, process_continuous_ae H, stop_isStoppingTime,
    stop_finite, stopped_value_nonmeasurable H hH⟩

end ProSto.Brownian.RawStoppingBoundary
