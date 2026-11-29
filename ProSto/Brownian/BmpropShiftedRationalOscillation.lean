import ProSto.Brownian.BmpropNoMonotoneInterval
import ProSto.Brownian.BmpropSmallTimeSupAssembly

/-!
# Local oscillations after a fixed time

Source: `ch-brownien.tex`, proof of `bmprop` (v), lines 710–714. The source
applies the small-time positive-supremum and negative-infimum conclusions to
the shifted increment process `t ↦ B_(q+t) - B_q`, which is Brownian by the
increment structure. This module carries out that shift and obtains strict
infimum/supremum oscillations on every right-neighborhood of one fixed
nonnegative time; the source later takes a countable intersection over rational
times. The Blumenthal zero-one law and adapted filtration needed by
the already formalized small-time result remain explicit inputs.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The local infimum/supremum oscillation event at a fixed nonnegative time. -/
def rightOscillationEvent
    {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} (q : ℝ≥0) : Set Ω :=
  {ω | ∀ ε : ℝ≥0, 0 < ε →
    sInf ((fun s : ℝ≥0 => B s ω) '' Set.Icc q (q + ε)) < B q ω ∧
    B q ω < sSup ((fun s : ℝ≥0 => B s ω) '' Set.Icc q (q + ε))}

/-- For one fixed rational time, the source's small-time oscillations applied
to the shifted Brownian motion give strict excursions on every right interval.
The zero-one law and adapted filtration are the interfaces from item (i) and
the natural filtration construction. -/
theorem ae_rightOscillation_at
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (brownian : IsBrownianReal B P)
    (q₀ : ℝ≥0)
    (F : MeasureTheory.Filtration ℝ≥0 mΩ)
    (hadapt : ∀ t, Measurable[F t]
      (fun ω => B (q₀ + t) ω - B q₀ ω))
    (hZeroOne : ∀ E, @MeasurableSet Ω mΩ E →
      MeasurableSet[bmpropF0plusAll F] E → P E = 0 ∨ P E = 1) :
    ∀ᵐ ω ∂P, ω ∈ rightOscillationEvent (B := B) q₀ := by
  let C : ℝ≥0 → Ω → ℝ := fun t ω => B (q₀ + t) ω - B q₀ ω
  have hC : IsBrownianReal C P := by
    simpa [C] using brownian.shift q₀
  have hPos : P (⋂ n, bmpropRationalEvent (B := C) n) = 1 :=
    probability_bmpropRationalIntersection_eq_one (brownian := hC)
      P F hadapt hZeroOne
  have hNegAdapt : ∀ t, Measurable[F t] (fun ω => -C t ω) := by
    intro t
    exact measurable_neg.comp (hadapt t)
  have hNeg : P (⋂ n, bmpropRationalEvent (B := fun t ω => -C t ω) n) = 1 :=
    probability_bmpropRationalIntersection_eq_one (brownian := hC.neg)
      P F hNegAdapt hZeroOne
  let Epos : Set Ω := ⋂ n, bmpropRationalEvent (B := C) n
  let Eneg : Set Ω := ⋂ n, bmpropRationalEvent (B := fun t ω => -C t ω) n
  have hEposMeas : MeasurableSet Epos :=
    bmpropF0plus_le_ambient F Epos
      (bmpropRationalIntersection_measurable_F0plus F hadapt)
  have hEnegMeas : MeasurableSet Eneg :=
    bmpropF0plus_le_ambient F Eneg
      (bmpropRationalIntersection_measurable_F0plus F hNegAdapt)
  have hEposAE : ∀ᵐ ω ∂P, ω ∈ Epos := by
    rw [ae_iff]
    change P Eposᶜ = 0
    rw [measure_compl hEposMeas (measure_ne_top _ _)]
    simp [Epos, hPos]
  have hEnegAE : ∀ᵐ ω ∂P, ω ∈ Eneg := by
    rw [ae_iff]
    change P Enegᶜ = 0
    rw [measure_compl hEnegMeas (measure_ne_top _ _)]
    simp [Eneg, hNeg]
  filter_upwards [hEposAE, hEnegAE, brownian.cont] with ω hωpos hωneg hcont
  intro ε hε
  obtain ⟨n, hn⟩ := exists_bmpropTime_le ε hε
  have hωpos' : ω ∈ ⋂ n, bmpropRationalEvent (B := C) n := by
    simpa [Epos] using hωpos
  have hωneg' : ω ∈ ⋂ n, bmpropRationalEvent (B := fun t ω => -C t ω) n := by
    simpa [Eneg] using hωneg
  have hposRat := (mem_rationalPositiveTimeEvent_iff (bmpropTime n) ω).mp
    (Set.mem_iInter.mp hωpos' n)
  have hnegRat := (mem_rationalPositiveTimeEvent_iff (bmpropTime n) ω).mp
    (Set.mem_iInter.mp hωneg' n)
  obtain ⟨rPos, hrPos0, hrPostime, hrPosval⟩ := hposRat
  obtain ⟨rNeg, hrNeg0, hrNegtime, hrNegval⟩ := hnegRat
  let tPos : ℝ≥0 := Real.toNNReal rPos
  let tNeg : ℝ≥0 := Real.toNNReal rNeg
  have htPos : tPos ≤ ε := le_trans hrPostime hn
  have htNeg : tNeg ≤ ε := le_trans hrNegtime hn
  have hcompact : IsCompact
      ((fun s : ℝ≥0 => B s ω) '' Set.Icc q₀ (q₀ + ε)) :=
    isCompact_Icc.image hcont
  have hInf : sInf ((fun u : ℝ≥0 => B u ω) '' Set.Icc q₀ (q₀ + ε)) < B q₀ ω := by
    have hexists : ∃ s : ℝ≥0, s ∈ Set.Icc q₀ (q₀ + ε) ∧ B s ω < B q₀ ω := by
      refine ⟨q₀ + tNeg, ?_, ?_⟩
      · exact ⟨le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ tNeg by positivity),
          add_le_add_right htNeg q₀⟩
      · have hshift : C tNeg ω = B (q₀ + tNeg) ω - B q₀ ω := rfl
        have hval : 0 < -C tNeg ω := by simpa [tNeg] using hrNegval
        linarith [hshift]
    obtain ⟨s, hs, hbelow⟩ := hexists
    exact lt_of_le_of_lt (csInf_le hcompact.bddBelow ⟨s, hs, rfl⟩) hbelow
  have hSup : B q₀ ω < sSup ((fun u : ℝ≥0 => B u ω) '' Set.Icc q₀ (q₀ + ε)) := by
    have hexists : ∃ t : ℝ≥0, t ∈ Set.Icc q₀ (q₀ + ε) ∧ B q₀ ω < B t ω := by
      refine ⟨q₀ + tPos, ?_, ?_⟩
      · exact ⟨le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ tPos by positivity),
          add_le_add_right htPos q₀⟩
      · have hshift : C tPos ω = B (q₀ + tPos) ω - B q₀ ω := rfl
        have hval : 0 < C tPos ω := by simpa [tPos] using hrPosval
        linarith [hshift]
    obtain ⟨t, ht, habove⟩ := hexists
    exact lt_of_lt_of_le habove (le_csSup hcompact.bddAbove ⟨t, ht, rfl⟩)
  exact ⟨hInf, hSup⟩

end ProSto.Brownian
