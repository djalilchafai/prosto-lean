import ProSto.Conditioning.ConditionalKernelRadonNikodym

/-!
# Lower-endpoint integral limit for rational conditional densities

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1062–1071. The
course obtains the lower endpoint limit from continuity of the measures
`νᵣ(B)=ρ(B×(-∞,r])`. This module proves the corresponding whole-space
integral limit along the integer thresholds `r=-n`, using the already
established Radon–Nikodym integral representation.

The almost-everywhere pointwise limit of the densities, and its extension
from integer to all rational thresholds, are separate steps and are not
claimed here.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- The joint event that the real coordinate lies below `-n`. -/
private def lowerEndpointSlice (n : ℕ) : Set (F × ℝ) :=
  Set.univ ×ˢ Set.Iic (-(n : ℝ))

/-- The whole-space integrals of the rational half-line densities tend to zero
along thresholds `-n`, as follows from continuity from above of the joint law. -/
theorem lintegral_jointRationalHalfLineDensity_negNat_tendsto_zero
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    Tendsto
      (fun n : ℕ => ∫⁻ y,
        jointRationalHalfLineDensity ρ (-(n : ℚ)) y ∂jointFirstMarginal ρ)
      atTop (𝓝 0) := by
  let s : ℕ → Set (F × ℝ) := lowerEndpointSlice
  have hs (n : ℕ) : MeasurableSet (s n) := by
    exact MeasurableSet.univ.prod (measurableSet_Iic)
  have hanti : Antitone s := by
    intro n m hnm
    apply Set.prod_mono Set.Subset.rfl
    intro z hz
    change z ≤ -(m : ℝ) at hz
    change z ≤ -(n : ℝ)
    have hnmR : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact hz.trans (neg_le_neg hnmR)
  have hinter : (⋂ n, s n) = ∅ := by
    ext p
    constructor
    · intro hp
      have hp' : ∀ n, p ∈ s n := Set.mem_iInter.mp hp
      obtain ⟨n, hn⟩ := exists_nat_gt (-p.2)
      have hpn : p.2 ≤ -(n : ℝ) := by
        simpa [s, lowerEndpointSlice] using hp' n
      have hn' : -p.2 < (n : ℝ) := by exact_mod_cast hn
      have hreverse : (n : ℝ) ≤ -p.2 := by nlinarith
      linarith
    · intro hp
      simp at hp
  have hmeasure : Tendsto (fun n => ρ (s n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop
      (μ := ρ) (fun n => (hs n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top ρ (s 0)⟩
    rw [hinter] at h
    change Tendsto (fun n => ρ (s n)) atTop (𝓝 (ρ ∅)) at h
    simpa using h
  have hIntegralEq (n : ℕ) :
      (∫⁻ y,
        jointRationalHalfLineDensity ρ (-(n : ℚ)) y ∂jointFirstMarginal ρ) =
        ρ (s n) := by
    have h := (exists_jointRationalHalfLineDensity ρ (-(n : ℚ))).2.2
      Set.univ MeasurableSet.univ
    simpa [s, lowerEndpointSlice, Rat.cast_neg, Rat.cast_natCast] using h.symm
  exact hmeasure.congr' (Filter.Eventually.of_forall fun n : ℕ => (hIntegralEq n).symm)

end ProSto.Conditioning
