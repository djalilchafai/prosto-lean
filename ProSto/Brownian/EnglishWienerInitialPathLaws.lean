import ProSto.Brownian.SourceWienerFullMeasureRestriction
import ProSto.Brownian.EnglishTimeInversionInitialBoundary
import ProSto.Brownian.EnglishBrownianMarkovShift

/-! The missing initial condition in the English path-law statements. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

/-- The two entire increment processes, including time zero, have the same law.
Comparison with the raw process characterizes the zero initial condition. -/
theorem english_brownian_shift_path_identDistrib_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsEnglishSourceBrownian d P B) (s : ℝ≥0) :
    let S := fun ω t => B (s+t) ω - B s ω
    let C := fun ω t => B t ω - B 0 ω
    IdentDistrib S C P P ∧ (IdentDistrib S (fun ω t => B t ω) P P ↔ ∀ᵐ ω ∂P, B 0 ω = 0) := by
  let S := fun ω t => sourceShiftedBrownian B s t ω
  let C := fun ω t => sourceShiftedBrownian B 0 t ω
  obtain ⟨X,Y,hmX,hmY,hX,hY,hl⟩ := source_wiener_original_processes_identDistrib
    (hB.shift_isFrench s) (ae_of_all _ (sourceShiftedBrownian_zero B s))
    (hB.shift_isFrench 0) (ae_of_all _ (sourceShiftedBrownian_zero B 0))
  let ev := fun (w : SourceWienerPath d) t => w t
  have hev : Measurable ev := Measurable.of_eval fun t => sourceWienerEvaluation_measurable d t
  have hs := IdentDistrib.of_ae_eq (hev.comp hmX).aemeasurable (hX.mono fun _ h => funext h)
  have hc := IdentDistrib.of_ae_eq (hev.comp hmY).aemeasurable (hY.mono fun _ h => funext h)
  have he : IdentDistrib S (fun ω t => B t ω - B 0 ω) P P := by
    simpa only [S,C,sourceShiftedBrownian,zero_add] using (hs.symm.trans (hl.comp hev)).trans hc
  refine ⟨he, ?_⟩
  constructor
  · intro h
    exact h.ae_snd (p := fun x => x 0 = 0) (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
      (ae_of_all _ (sourceShiftedBrownian_zero B s))
  · intro h
    apply he.trans (IdentDistrib.of_ae_eq he.aemeasurable_snd ?_)
    filter_upwards [h] with ω hω
    funext t
    simp [hω]

theorem english_brownian_shift_nonzero_start_counterexample (s : ℝ≥0) :
    let B := englishDeterministicNonzeroStart
    let P := brownianSourceVectorProbability 1
    IsEnglishSourceBrownian 1 P B ∧
    ¬ IdentDistrib (fun ω t => B (s+t) ω-B s ω) (fun ω t => B t ω) P P := by
  refine ⟨englishDeterministicNonzeroStart_isEnglish, fun h => ?_⟩
  have hz := (english_brownian_shift_path_identDistrib_iff _ _ englishDeterministicNonzeroStart_isEnglish s).2.mp h
  obtain ⟨ω,hzero,hone⟩ := (hz.and englishDeterministicNonzeroStart_initial).exists
  exact zero_ne_one (hzero.symm.trans hone)

/-- A measurable path on a probability-preserving restriction that coincides
with the original trajectories and has Wiener law forces a zero initial state. -/
theorem english_wiener_restriction_forces_zero {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hm : Measurable (B 0)) {ι : Ξ → Ω} (hι : MeasurePreserving ι Q P)
    {X : Ξ → SourceWienerPath d} (hX : HasLaw X (sourceWienerMeasure d) Q)
    (he : ∀ᵐ ξ ∂Q, X ξ 0 = B 0 (ι ξ)) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have hz := (hX.ae_iff (p := fun w => w 0 = 0)
    ((sourceWienerEvaluation_measurable d 0).eq measurable_const)).mpr (sourceWienerEvaluation_zero_ae d)
  apply (hι.hasLaw.ae_iff (p := fun ω => B 0 ω = 0) (hm.eq measurable_const)).mp
  filter_upwards [hz,he] with ξ h1 h2 using h2.symm.trans h1

/-- Concrete English Brownian motions with everywhere continuous trajectories and
different path laws. The started-at-one process also fails after every full-measure
restriction, with the exact original trajectories retained. -/
theorem english_wiener_paths_nonzero_start_counterexample :
    let P := brownianSourceVectorProbability 1
    let B := brownianSourceVectorModel 1
    let D := englishDeterministicNonzeroStart
    IsEnglishSourceBrownian 1 P B ∧ IsEnglishSourceBrownian 1 P D ∧
    ∃ X Y : BrownianSourceVectorSample 1 → SourceWienerPath 1,
      Measurable X ∧ Measurable Y ∧ (∀ ω t, X ω t = B t ω) ∧ (∀ ω t, Y ω t = D t ω) ∧
      HasLaw X (sourceWienerMeasure 1) P ∧ ¬ IdentDistrib X Y P P ∧
      ∀ T : Set (BrownianSourceVectorSample 1), MeasurableSet T → P T = 1 →
        ∀ W : T → SourceWienerPath 1, (∀ ω t, W ω t = D t ω.val) →
          ¬ HasLaw W (sourceWienerMeasure 1) (P.comap Subtype.val) := by
  let P := brownianSourceVectorProbability 1
  let X := sourceWienerModelPath 1
  let Y := fun ω : BrownianSourceVectorSample 1 =>
    X ω + ContinuousMap.const ℝ≥0 (1 : Fin 1 → ℝ)
  have hmX := sourceWienerModelPath_measurable 1
  have hmY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr
    (fun t => (brownianSourceVectorModel_measurable 1 t).add measurable_const)
  have impossible : ¬ ∀ᵐ ω ∂P, englishDeterministicNonzeroStart 0 ω = 0 := by
    intro h
    obtain ⟨ω,hzero,hone⟩ := (h.and englishDeterministicNonzeroStart_initial).exists
    exact zero_ne_one (hzero.symm.trans hone)
  refine ⟨englishBrownian_actual_vector_model 1,englishDeterministicNonzeroStart_isEnglish,
    X,Y,hmX,hmY,fun _ _ => rfl,fun _ _ => rfl,sourceWienerModelPath_hasLaw 1,?_,?_⟩
  · intro he
    exact impossible (he.ae_snd (p := fun w => w 0 = 0)
      (measurableSet_eq_fun (sourceWienerEvaluation_measurable 1 0) measurable_const)
      (brownianSourceVectorModel_zero_ae 1))
  · intro T hT hmass W hW hLaw
    have hι : MeasurePreserving (Subtype.val : T → BrownianSourceVectorSample 1) (P.comap Subtype.val) P :=
      ⟨measurable_subtype_coe, (map_comap_subtype_coe hT P).trans
        (Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hT).mpr hmass))⟩
    exact impossible (english_wiener_restriction_forces_zero
      (englishDeterministicNonzeroStart_isEnglish.measurable 0) hι hLaw (ae_of_all _ fun ω => hW ω 0))

end ProSto.Brownian
