import ProSto.Brownian.EnglishStrongLawIndependentBlockTail
import ProSto.Brownian.EnglishStrongLawTailRawBoundary
import ProSto.Poisson.PoissonStoppingDyadicCells
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! A single event in the raw tail sigma-field describes the original real-time
strong-law event on every continuous sample. The two events agree almost
surely for Brownian motion, and agree as sets with everywhere continuity. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private def grid (q : ℕ × ℕ) : ℝ≥0 := poissonDyadicTime q.1 q.2

def englishStrongLawGridEvent {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) : Set Ω :=
  {ω | Tendsto (fun q => X (grid q) ω / (grid q:ℝ)) (comap grid atTop) (𝓝 0)}

theorem english_strong_law_grid_event_continuous {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : Continuous (fun t => X t ω)) : ω ∈ englishStrongLawGridEvent X ↔
      Tendsto (fun t : ℝ≥0 => X t ω / (t:ℝ)) atTop (𝓝 0) := by
  let f := fun t : ℝ≥0 => X t ω / (t:ℝ)
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hg := (Metric.tendsto_nhds.mp h) (ε/2) (half_pos hε)
    obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp hg)
    refine ⟨max R 1,fun t ht => ?_⟩
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans ht)
    have hf : ContinuousAt f t := hc.continuousAt.div continuous_subtype_val.continuousAt (by exact_mod_cast htpos.ne')
    have hlim := (hf.tendsto.comp (poissonDyadicUpper_tendsto t)).dist (tendsto_const_nhds (x := (0:ℝ)))
    have hbound : ∀ n, dist (f (poissonDyadicUpper n t)) 0 ≤ ε/2 := fun n =>
      (hR (poissonDyadicUpper n t) (((le_max_left R 1).trans ht).trans (poissonDyadicUpper_gt n t).le)
        (n,⌊t*2^n⌋₊+1) rfl).le
    exact (le_of_tendsto hlim (Eventually.of_forall hbound)).trans_lt (half_lt_self hε)
  · intro h
    exact h.comp tendsto_comap

theorem english_strong_law_grid_event_tail {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) :
    MeasurableSet[limsup (englishBrownianUnitField X) atTop] (englishStrongLawGridEvent X) := by
  rw [limsup_eq_iInf_iSup_of_nat',MeasurableSpace.measurableSet_iInf]
  intro n
  have hf : (⨆ i : ℕ, englishBrownianUnitField X (i+n)) = englishBrownianFutureField X n := by
    simpa only [Nat.add_comm] using english_strong_law_block_field_eq X n
  rw [hf]
  let Y := fun (q : ℕ × ℕ) (ω : Ω) => if n ≤ grid q then (X (grid q) ω-X n ω)/(grid q:ℝ) else 0
  have hY (q : ℕ × ℕ) : Measurable[englishBrownianFutureField X n] (Y q) := by
    by_cases h : (n:ℝ≥0) ≤ grid q
    · have hX : Measurable[englishBrownianFutureField X n] (fun ω => X (grid q) ω-X n ω) :=
        Measurable.of_comap_le (le_iSup_of_le (⟨grid q,h⟩ : Ici (n:ℝ≥0)) le_rfl)
      simpa [Y,h] using hX.div_const (grid q:ℝ)
    · simp [Y,h]
  have he : englishStrongLawGridEvent X =
      {ω | Tendsto (fun q => Y q ω) (comap grid atTop) (𝓝 0)} := by
    ext ω
    let l := comap grid atTop
    have hn : Tendsto (fun q => X n ω / (grid q:ℝ)) l (𝓝 0) := by
      have hR : Tendsto (fun t : ℝ≥0 => (t:ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
        (((tendsto_inv_atTop_zero.comp hR).comp (tendsto_comap : Tendsto grid l atTop)).const_mul (X n ω))
    have hq : ∀ᶠ q in l, (n:ℝ≥0) ≤ grid q := tendsto_comap.eventually (eventually_ge_atTop _)
    have hr : (fun q => Y q ω) =ᶠ[l] fun q => X (grid q) ω / (grid q:ℝ) - X n ω / (grid q:ℝ) :=
      hq.mono fun q h => by simp [Y,h,sub_div]
    constructor
    · intro h
      have h' : Tendsto (fun q => X (grid q) ω / (grid q:ℝ)) l (𝓝 0) := h
      exact ((h'.sub hn).congr' hr.symm) |>.mono_right (by simp)
    · intro h
      have h' := (show Tendsto (fun q => Y q ω) l (𝓝 0) from h).congr' hr
      change Tendsto (fun q => X (grid q) ω / (grid q:ℝ)) l (𝓝 0)
      simpa only [sub_add_cancel,add_zero] using h'.add hn
  rw [he]
  exact measurableSet_tendsto (𝓝 (0:ℝ)) hY

theorem english_strong_law_original_tail_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → Fin 1 → ℝ)
    (hB : IsFrenchSourceBrownian 1 P B) :
    let X := fun t ω => B t ω 0
    let A := {ω | Tendsto (fun t : ℝ≥0 => X t ω / (t:ℝ)) atTop (𝓝 0)}
    let G := limsup (englishBrownianUnitField X) atTop
    MeasurableSet[G] (englishStrongLawGridEvent X) ∧ A =ᵐ[P] englishStrongLawGridEvent X ∧
    (P A = 0 ∨ P A = 1) ∧
    ((∀ ω, Continuous (fun t => X t ω)) → MeasurableSet[G] A) := by
  let X := fun t ω => B t ω 0
  let A := {ω | Tendsto (fun t : ℝ≥0 => X t ω / (t:ℝ)) atTop (𝓝 0)}
  have hm := english_strong_law_grid_event_tail X
  have he : A =ᵐ[P] englishStrongLawGridEvent X := by
    filter_upwards [hB.continuous_ae] with ω h
    exact propext (english_strong_law_grid_event_continuous X ω ((continuous_apply 0).comp h)).symm
  refine ⟨hm,he,?_,fun hc => ?_⟩
  · change P A = 0 ∨ P A = 1
    rw [measure_congr he]
    exact (english_strong_law_unit_fields_independent P B hB).2 _ hm
  · have h : A = englishStrongLawGridEvent X := Set.ext fun ω =>
      (english_strong_law_grid_event_continuous X ω (hc ω)).symm
    change MeasurableSet[limsup (englishBrownianUnitField X) atTop] A
    rw [h]
    exact hm

end ProSto.Brownian
