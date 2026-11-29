import ProSto.Poisson.GeometricMemorylessnessForward
import ProSto.Poisson.GeometricMemorylessnessReverse

/-! Full geometric characterization `geomem`, ch-poisson.tex:69–89.
A law on N* is encoded on N with zero mass at zero; subtracting one gives
Mathlib's failure-count convention. Nondegenerate parameters and positivity
of all conditioning events are derived, not additional assumptions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Residual-law equality itself excludes zero-probability conditioning tails. -/
theorem geometric_memoryless_positive_tails
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hLaw : ∀ n : ℕ, (ProbabilityTheory.cond μ (Ioi n)).map (fun x : ℕ => x - n) = μ) :
    ∀ n : ℕ, μ (Ioi n) ≠ 0 := by
  intro n hz
  have h := congrArg (fun ν : Measure ℕ => ν Set.univ) (hLaw n)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ] at h
  have hc : ProbabilityTheory.cond μ (Ioi n) Set.univ = 0 := by
    rw [ProbabilityTheory.cond_apply' MeasurableSet.univ μ, inter_univ, hz]
    simp
  simp only [preimage_univ, hc, measure_univ, zero_ne_one] at h

/-- Exact source parameter and positive support, with no tail-positivity premise. -/
theorem geometric_memorylessness_source_iff
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hZero : μ {0} = 0) :
    (∃ p : unitInterval, (0 : ℝ) < p ∧ (p : ℝ) < 1 ∧
      (p : ℝ) = (μ {1}).toReal ∧
      μ.map (fun x : ℕ => x - 1) = geometricMeasure p) ↔
    (∀ n : ℕ, (ProbabilityTheory.cond μ (Ioi n)).map (fun x : ℕ => x - n) = μ) := by
  constructor
  · rintro ⟨p, hp0, hp1, _, hGeo⟩
    apply GeometricMemorylessnessReverse.geometric_law_implies_memoryless μ hZero p
      (fun h => by have hh := congrArg (fun z : unitInterval => (z : ℝ)) h; change (p : ℝ) = 0 at hh; linarith)
      (fun h => by have hh := congrArg (fun z : unitInterval => (z : ℝ)) h; change (p : ℝ) = 1 at hh; linarith) hGeo
  · intro hLaw
    have hPos := geometric_memoryless_positive_tails μ hLaw
    obtain ⟨p, hp, hGeo⟩ :=
      GeometricMemorylessnessForward.shifted_law_is_geometric_of_memoryless μ hZero hPos hLaw
    have hShiftTail : (μ.map (fun x : ℕ => x - 1)) (Ici 1) = μ (Ioi 1) := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp only [mem_preimage, mem_Ici, mem_Ioi]
      omega
    have hpNe0 : p ≠ 0 := by
      intro hp0
      have hz : μ (Ioi 1) = 0 := by
        rw [← hShiftTail, hGeo, hp0, geometricMeasure]
        simp
      exact hPos 1 hz
    have hTailPos : 0 < (μ (Ioi 1)).toReal :=
      ENNReal.toReal_pos (hPos 1) (measure_ne_top μ _)
    have hpPos : (0 : ℝ) < p :=
      lt_of_le_of_ne p.property.1 (fun h => hpNe0 (Subtype.ext h.symm))
    have hpLt : (p : ℝ) < 1 := by linarith
    have hTail0 : μ (Ioi 0) = 1 := by
      have hSet : (Ioi 0 : Set ℕ) = ({0} : Set ℕ)ᶜ := by ext x; simp only [mem_Ioi, mem_compl_iff, mem_singleton_iff]; omega
      rw [hSet, measure_compl (measurableSet_singleton 0) (measure_ne_top μ _), hZero, measure_univ]
      simp
    have hPart : μ {1} + μ (Ioi 1) = 1 := by
      have hCover : ({1} : Set ℕ) ∪ Ioi 1 = Ioi 0 := by ext x; simp; omega
      rw [← measure_union (by simp : Disjoint ({1} : Set ℕ) (Ioi 1)) measurableSet_Ioi,
        hCover, hTail0]
    have hReal := congrArg ENNReal.toReal hPart
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at hReal
    exact ⟨p, hpPos, hpLt, by linarith, hGeo⟩

end ProSto.Poisson
