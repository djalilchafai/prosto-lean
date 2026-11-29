import ProSto.Conditioning.SourceKernelNoiseOutsourcing

/-!
# Noise outsourcing on an extension of the original probability model

Source: `ch-conditionnement.tex:claim-908-153`, lines 908–940, especially
the noise-outsourcing footnote at lines 919–923.

The existing kernel randomization constructs the sampler under the law of
`Y` times uniform measure. Here the probability extension is the original
space times `[0,1]`: its first projection preserves the original measure,
the auxiliary coordinate is uniform and independent of the lifted `Y`, and
the sampled pair has the original joint law. Nonemptiness of the target is
derived from the original probability model and `X`, not added as a premise.

Proof order:
1. Map the original product extension along `(Y,id)` to obtain
   `law(Y) × uniform`.
2. Use the standard-Borel kernel sampler supplied by
   `sourceNoiseOutsourcing`.
3. Verify the original-space projection, independence and uniformity.
4. Transport the sampler's joint-law identity through the map in step 1.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace ProSto.Conditioning

/-- Observing `Y` on the original product extension, together with its
uniform coordinate, gives exactly `law(Y) × uniform`. -/
theorem sourceOriginalNoise_observation_uniform_jointLaw
    {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → F) (hY : Measurable Y) :
    (P.prod (volume : Measure I)).map (fun p : Ω × I => (Y p.1, p.2)) =
      (P.map Y).prod (volume : Measure I) := by
  have hMap : (Prod.map Y (id : I → I)) =
      (fun p : Ω × I => (Y p.1, p.2)) := by
    funext p
    rcases p with ⟨ω, u⟩
    rfl
  simpa only [Measure.map_id, hMap] using
    (Measure.map_prod_map P (volume : Measure I) hY measurable_id).symm

/-- The source's noise outsourcing on a genuine extension of its original
probability space. The lifted observation remains `Y ∘ fst`; an independent
uniform second coordinate drives the measurable sampler. -/
theorem sourceNoiseOutsourcing_original_probability_extension
    {Ω F E : Type*} [MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    [StandardBorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y) :
    ∃ φ : F × I → E, Measurable φ ∧
      IsProbabilityMeasure (P.prod (volume : Measure I)) ∧
      MeasurePreserving (Prod.fst : Ω × I → Ω)
        (P.prod (volume : Measure I)) P ∧
      IndepFun (fun p : Ω × I => Y p.1) (Prod.snd : Ω × I → I)
        (P.prod (volume : Measure I)) ∧
      (P.prod (volume : Measure I)).map (Prod.snd : Ω × I → I) =
        (volume : Measure I) ∧
      P.map (fun ω => (X ω, Y ω)) =
        (P.prod (volume : Measure I)).map
          (fun p : Ω × I => (φ (Y p.1, p.2), Y p.1)) ∧
      (P.prod (volume : Measure I)).map (fun p : Ω × I => (X p.1, Y p.1)) =
        (P.prod (volume : Measure I)).map
          (fun p : Ω × I => (φ (Y p.1, p.2), Y p.1)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty E := Nonempty.map X inferInstance
  obtain ⟨φ, hφ, _, _, hOriginalJoint⟩ :=
    sourceNoiseOutsourcing P X Y hX hY
  have hProjection : MeasurePreserving (Prod.fst : Ω × I → Ω)
      (P.prod (volume : Measure I)) P := by
    exact ⟨measurable_fst, by simp⟩
  have hCoordinates : IndepFun (Prod.fst : Ω × I → Ω) (Prod.snd : Ω × I → I)
      (P.prod (volume : Measure I)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp
  have hIndependent : IndepFun (fun p : Ω × I => Y p.1)
      (Prod.snd : Ω × I → I) (P.prod (volume : Measure I)) := by
    simpa only [Function.comp_def, id_eq] using hCoordinates.comp hY measurable_id
  have hUniform : (P.prod (volume : Measure I)).map (Prod.snd : Ω × I → I) =
      (volume : Measure I) := by simp
  have hObservedJoint := sourceOriginalNoise_observation_uniform_jointLaw P Y hY
  have hLiftMeas : Measurable (fun p : Ω × I => (Y p.1, p.2)) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  have hJoint : P.map (fun ω => (X ω, Y ω)) =
      (P.prod (volume : Measure I)).map
        (fun p : Ω × I => (φ (Y p.1, p.2), Y p.1)) := by
    calc
      P.map (fun ω => (X ω, Y ω)) =
          ((P.map Y).prod (volume : Measure I)).map
            (fun p : F × I => (φ p, p.1)) := hOriginalJoint
      _ = ((P.prod (volume : Measure I)).map
            (fun p : Ω × I => (Y p.1, p.2))).map
            (fun p : F × I => (φ p, p.1)) := by rw [hObservedJoint]
      _ = (P.prod (volume : Measure I)).map
            (fun p : Ω × I => (φ (Y p.1, p.2), Y p.1)) := by
        simpa only [Function.comp_def] using
          (Measure.map_map (μ := P.prod (volume : Measure I))
            (hφ.prodMk measurable_fst) hLiftMeas)
  have hLiftOriginal :
      (P.prod (volume : Measure I)).map (fun p : Ω × I => (X p.1, Y p.1)) =
        P.map (fun ω => (X ω, Y ω)) := by
    simpa only [Function.comp_def, hProjection.map_eq] using
      (Measure.map_map (μ := P.prod (volume : Measure I))
        (hX.prodMk hY) measurable_fst).symm
  exact ⟨φ, hφ, inferInstance, hProjection, hIndependent, hUniform,
    hJoint, hLiftOriginal.trans hJoint⟩

end ProSto.Conditioning
