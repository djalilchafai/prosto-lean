import ProSto.Basics.IidRealLILArrayStepLaw
import ProSto.Basics.IidRealLILExcursionPathBound

/-! A common measurable continuous-path representative of the actual future
at each recursive stop, and the actual stopped excursion square built from
it. Each fresh path/interval pair has its derived product law. Only identical
excursion marginals are used later; no excursion-independence premise is added.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILArrayFreshPath {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G) → C(ℝ≥0, ℝ) :=
  Classical.choose (iidRealLIL_array_fresh_path_pair Q G B hB hm n)

theorem iidRealLILArrayFreshPath_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    Measurable (iidRealLILArrayFreshPath Q G B hB hm n) :=
  (Classical.choose_spec (iidRealLIL_array_fresh_path_pair Q G B hB hm n)).1

theorem iidRealLILArrayFreshPath_actual {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ n t,
      iidRealLILArrayFreshPath Q G B hB hm n z t =
        iidRealLILShiftedAfterStop (fun s z => B s z.1) (iidRealLILArrayTimes Q G B n) t z :=
  ae_all_iff.mpr fun n => (Classical.choose_spec (iidRealLIL_array_fresh_path_pair Q G B hB hm n)).2.1

theorem iidRealLILArrayFreshPath_pair_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    HasLaw (fun z => (iidRealLILArrayFreshPath Q G B hB hm n z, z.2 n))
      (iidRealLILScalarWienerMeasure.prod G) (iidRealLILAuxiliaryProduct Q G).completion := by
  let P := iidRealLILAuxiliaryProduct Q G
  have hmZraw : Measurable (fun z : Ω × (ℕ → ℝ≥0 × ℝ≥0) => z.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have hmZ : Measurable (fun z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P => z.2 n) :=
    fun A hA => (hmZraw hA).nullMeasurableSet
  refine ⟨((iidRealLILArrayFreshPath_measurable Q G B hB hm n).prodMk hmZ).aemeasurable, ?_⟩
  have hh := (Classical.choose_spec (iidRealLIL_array_fresh_path_pair Q G B hB hm n)).2.2
    univ MeasurableSet.univ
  letI := brownian_completion_isProbability P
  simpa only [iidRealLILArrayFreshPath, Measure.restrict_univ, measure_univ, one_smul] using hh

def iidRealLILExcursionSquareLaw (G : Measure (ℝ≥0 × ℝ≥0)) : Measure ℝ≥0∞ :=
  (iidRealLILScalarWienerMeasure.prod G).map iidRealLILPathExcursionSquare

def iidRealLILArrayExcursionSquare {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) : ℝ≥0∞ :=
  iidRealLILPathExcursionSquare (iidRealLILArrayFreshPath Q G B hB hm n z, z.2 n)

theorem iidRealLILArrayExcursionSquare_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    HasLaw (iidRealLILArrayExcursionSquare Q G B hB hm n) (iidRealLILExcursionSquareLaw G)
      (iidRealLILAuxiliaryProduct Q G).completion := by
  have hh := iidRealLILArrayFreshPath_pair_hasLaw Q G B hB hm n
  refine ⟨iidRealLILPathExcursionSquare_measurable.comp_aemeasurable hh.aemeasurable, ?_⟩
  change (iidRealLILAuxiliaryProduct Q G).completion.map
    (iidRealLILPathExcursionSquare ∘ fun z => (iidRealLILArrayFreshPath Q G B hB hm n z, z.2 n)) = _
  rw [← AEMeasurable.map_map_of_aemeasurable iidRealLILPathExcursionSquare_measurable.aemeasurable hh.aemeasurable,
    hh.map_eq]
  rfl

theorem iidRealLILArrayExcursionSquare_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    IdentDistrib (iidRealLILArrayExcursionSquare Q G B hB hm n)
      (iidRealLILArrayExcursionSquare Q G B hB hm 0)
      (iidRealLILAuxiliaryProduct Q G).completion (iidRealLILAuxiliaryProduct Q G).completion := by
  have hn := iidRealLILArrayExcursionSquare_hasLaw Q G B hB hm n
  have h0 := iidRealLILArrayExcursionSquare_hasLaw Q G B hB hm 0
  exact ⟨hn.aemeasurable, h0.aemeasurable, hn.map_eq.trans h0.map_eq.symm⟩

end ProSto.Basics
