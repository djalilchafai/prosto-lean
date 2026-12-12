import ProSto.Appendices.SourceTotalVariationCoupling

/-!
# All source variation formulas for arbitrary countable probability measures

Source: `ch-appendices.tex:vt` (i)–(iv). Normalizations, real set masses and
integrals are derived from the original measures. The proof uses the source
positive/negative split and the already proved countable duality and overlap.
-/
open MeasureTheory Classical
noncomputable section
namespace ProSto.Appendices
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceBoundedTestValues (μ ν : Measure E) : Set ℝ :=
  Set.range fun f : {f : E → ℝ // ∀ x, |f x| ≤ 1} =>
    |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)|

theorem sourceBoundedTestValues_eq (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceBoundedTestValues μ ν =
      boundedPairingValues (sourceProbabilityMass μ) (sourceProbabilityMass ν) := by
  unfold sourceBoundedTestValues boundedPairingValues
  congr 1
  funext f
  rw [sourceProbabilityMeasure_integral μ f.val 1 (by norm_num) f.property,
    sourceProbabilityMeasure_integral ν f.val 1 (by norm_num) f.property]

theorem sourceTotalVariation_halfL1 (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν =
      (∑' x, |sourceProbabilityMass μ x - sourceProbabilityMass ν x|) / 2 := by
  rw [sourceTotalVariation_eq_mass, setSupTotalVariation_eq_countableTotalVariation _ _
    (sourceProbabilityMass_hasSum μ) (sourceProbabilityMass_hasSum ν)]
  rfl

/-- The maximizing set in the source uses ≥, including all tied atoms. -/
theorem sourceTotalVariation_attained (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let A := {x | sourceProbabilityMass μ x ≥ sourceProbabilityMass ν x}
    sourceTotalVariation μ ν = |(μ A).toReal - (ν A).toReal| := by
  let p := sourceProbabilityMass μ
  let q := sourceProbabilityMass ν
  let A := {x | p x ≥ q x}
  let d := fun x => p x - q x
  have hp := sourceProbabilityMass_hasSum μ
  have hq := sourceProbabilityMass_hasSum ν
  have hd : Summable d := hp.summable.sub hq.summable
  have ht : (∑' x, d x) = 0 := by
    rw [Summable.tsum_sub hp.summable hq.summable, hp.tsum_eq, hq.tsum_eq, sub_self]
  let s := ∑' x : A, d x
  let c := ∑' x : (Aᶜ : Set E), d x
  have hsc : s + c = 0 := by
    simpa only [s, c, ht] using hd.tsum_subtype_add_tsum_subtype_compl A
  have hpos (x : A) : 0 ≤ d x := sub_nonneg.mpr x.property
  have hneg (x : (Aᶜ : Set E)) : d x ≤ 0 := sub_nonpos.mpr (le_of_not_ge x.property)
  have hs : 0 ≤ s := tsum_nonneg hpos
  have hsa : (∑' x : A, |d x|) = s := tsum_congr fun x => abs_of_nonneg (hpos x)
  have hca : (∑' x : (Aᶜ : Set E), |d x|) = -c := by
    calc
      _ = ∑' x : (Aᶜ : Set E), -d x := tsum_congr fun x => abs_of_nonpos (hneg x)
      _ = -c := tsum_neg
  have hl1 : (∑' x, |d x|) = 2 * s := by
    have hh := hd.abs.tsum_subtype_add_tsum_subtype_compl A
    rw [hsa, hca] at hh
    linarith
  have hmass : (μ A).toReal - (ν A).toReal = s := by
    rw [← sourceProbabilityMass_set μ A, ← sourceProbabilityMass_set ν A]
    exact (Summable.tsum_sub (hp.summable.subtype (· ∈ A)) (hq.summable.subtype (· ∈ A))).symm
  change sourceTotalVariation μ ν = |(μ A).toReal - (ν A).toReal|
  rw [sourceTotalVariation_halfL1, hmass, abs_of_nonneg hs]
  change (∑' x, |d x|) / 2 = s
  rw [hl1]
  ring

/-- Functional duality and attainment at the literal source sign function. -/
theorem sourceTotalVariation_duality (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν = (sSup (sourceBoundedTestValues μ ν)) / 2 ∧
    (let f := setSignFunction {x | sourceProbabilityMass μ x ≥ sourceProbabilityMass ν x}
     sourceTotalVariation μ ν = |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| / 2) := by
  obtain ⟨hSup, hsign⟩ := boundedPairingSup_eq_l1_and_attained
    (sourceProbabilityMass μ) (sourceProbabilityMass ν)
    (sourceProbabilityMass_hasSum μ) (sourceProbabilityMass_hasSum ν)
  constructor
  · rw [sourceBoundedTestValues_eq, hSup, sourceTotalVariation_halfL1]
  · dsimp only
    have hb (x : E) : |setSignFunction
        {x | sourceProbabilityMass μ x ≥ sourceProbabilityMass ν x} x| ≤ 1 := by
      unfold setSignFunction
      split_ifs <;> norm_num
    rw [sourceProbabilityMeasure_integral μ _ 1 (by norm_num) hb,
      sourceProbabilityMeasure_integral ν _ 1 (by norm_num) hb, hsign,
      sourceTotalVariation_halfL1]

/-- The source overlap and disjoint-support characterizations. -/
theorem sourceTotalVariation_overlap (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν =
      1 - ∑' x, min (sourceProbabilityMass μ x) (sourceProbabilityMass ν x) ∧
    (sourceTotalVariation μ ν = 1 ↔
      Disjoint {x | μ {x} ≠ 0} {x | ν {x} ≠ 0}) := by
  have hp := sourceProbabilityMass_hasSum μ
  have hq := sourceProbabilityMass_hasSum ν
  have hpn (x : E) : 0 ≤ sourceProbabilityMass μ x := ENNReal.toReal_nonneg
  have hqn (x : E) : 0 ≤ sourceProbabilityMass ν x := ENNReal.toReal_nonneg
  rw [sourceTotalVariation_eq_mass]
  constructor
  · have hh := countableOverlap_eq_one_sub_totalVariation _ _ hp hq hpn hqn
    unfold countableOverlap at hh
    linarith
  · have hh := setSupTotalVariation_eq_one_iff_supports_disjoint _ _ hp hq hpn hqn
    have hsupp (ρ : Measure E) [IsProbabilityMeasure ρ] :
        {x | sourceProbabilityMass ρ x ≠ 0} = {x | ρ {x} ≠ 0} := by
      ext x
      change (ρ {x}).toReal ≠ 0 ↔ ρ {x} ≠ 0
      constructor
      · intro hx
        exact (ENNReal.toReal_ne_zero.mp hx).1
      · intro hx
        exact ENNReal.toReal_ne_zero.mpr ⟨hx, measure_ne_top ρ {x}⟩
    rwa [hsupp μ, hsupp ν] at hh

end ProSto.Appendices
