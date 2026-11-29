import ProSto.Basics.IidRealLILArrayEmbedding
import ProSto.Basics.IidRealLILPathRepresentativeIndependence
import ProSto.Basics.IidRealLILRestrictedPairLaw

/-! The actual fresh Brownian path and fresh interval at each recursive
embedding stop have their product law under every preceding-past event.
The Brownian future, interval freshness, common continuous representative
and restricted joint law are all derived from the constructed product model.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian ProSto.Poisson
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

@[instance_reducible] def iidRealLILArrayPastSigma {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) :=
  @sourcePoissonStoppingSigma
    (NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) inferInstance
    (iidRealLILPrefixCompletedFiltration Q G B hm n) (iidRealLILArrayTimes Q G B n)
    (iidRealLILArrayTimes_stopping Q G B hB hm n)

theorem iidRealLIL_array_fresh_path_pair {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    ∃ Y : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G) → C(ℝ≥0, ℝ),
      Measurable Y ∧
      (∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ t,
        Y z t = iidRealLILShiftedAfterStop (fun s z => B s z.1) (iidRealLILArrayTimes Q G B n) t z) ∧
      (∀ E, MeasurableSet[iidRealLILArrayPastSigma Q G B hB hm n] E →
        ((iidRealLILAuxiliaryProduct Q G).completion.restrict E).map (fun z => (Y z, z.2 n)) =
          (iidRealLILAuxiliaryProduct Q G).completion E • iidRealLILScalarWienerMeasure.prod G) := by
  let P := iidRealLILAuxiliaryProduct Q G
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  let mS : MeasurableSpace S := inferInstance
  let F := iidRealLILPrefixCompletedFiltration Q G B hm (n+1)
  let T := iidRealLILArrayTimes Q G B n
  let BP : ℝ≥0 → S → ℝ := fun t z => B t z.1
  letI := brownian_completion_isProbability P
  have hFB := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm (n+1)
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  have hmBc (t : ℝ≥0) : Measurable (BP t) :=
    ((measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)).mono (F.le t) le_rfl
  have hstop : IsStoppingTime F T := fun t =>
    iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
      (iidRealLILArrayTimes_stopping Q G B hB hm n t)
  have hfinite : ∀ᵐ z ∂P.completion, T z < ∞ :=
    (iidRealLILArrayTimes_finite Q G B hB hm).mono fun _ h => h n
  have hs := iidRealLIL_stopped_Brownian P.completion F BP hBc hmBc hFB T hstop hfinite
  let D : ℝ≥0 → S → ℝ := iidRealLILShiftedAfterStop BP T
  have hmD (t : ℝ≥0) : Measurable (D t) := (measurable_pi_apply t).comp hs.1
  obtain ⟨Y, hY, heY, hLY⟩ := iidRealLIL_scalar_continuous_path_representative
    P.completion D hs.2.1 hmD
  let mNext := @sourcePoissonStoppingSigma S inferInstance F T hstop
  let mPast := iidRealLILArrayPastSigma Q G B hB hm n
  letI : MeasurableSpace S := mS
  have hle : mPast ≤ mNext := iidRealLIL_stoppingSigma_mono _ _
    (iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n)) T
    (iidRealLILArrayTimes_stopping Q G B hB hm n) hstop
  have hYi : Indep (MeasurableSpace.comap Y inferInstance) mNext P.completion :=
    iidRealLIL_path_representative_independence P.completion (scalarBrownianStoppedShift BP T) Y hY
      (fun t => heY.mono fun _ h => h t) mNext hs.2.2.2
  have hZi : Indep (MeasurableSpace.comap (fun z : S => z.2 n) inferInstance) mPast P.completion :=
    iidRealLIL_fresh_coordinate_independent_stopping_prefix Q G B hm n T
      (iidRealLILArrayTimes_stopping Q G B hB hm n) hfinite
  have hZm : @Measurable S (ℝ≥0 × ℝ≥0) mNext inferInstance (fun z => z.2 n) :=
    (iidRealLILPrefixCompleted_coordinate Q G B hm (n+1) (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) 0).mono
      (iidRealLIL_initial_le_stoppingSigma F T hstop) le_rfl
  have hZraw : Measurable (fun z : Ω × (ℕ → ℝ≥0 × ℝ≥0) => z.2 n) :=
    (measurable_pi_apply n).comp measurable_snd
  have hZ : Measurable (fun z : S => z.2 n) := fun A hA => (hZraw hA).nullMeasurableSet
  have hLZ : HasLaw (fun z : S => z.2 n) G P.completion := by
    refine ⟨hZ.aemeasurable, ?_⟩
    rw [iidRealLIL_completion_map P _ hZraw]
    exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => G) n).hasLaw.comp
      (measurePreserving_snd (μ := Q) (ν := Measure.infinitePi (fun _ : ℕ => G))).hasLaw).map_eq
  refine ⟨Y, hY, heY, ?_⟩
  intro E hE
  exact iidRealLIL_restricted_pair_law P.completion iidRealLILScalarWienerMeasure G Y
    (fun z : S => z.2 n) hY hZ hLY hLZ mPast mNext hle hYi hZi hZm E hE

end ProSto.Basics
