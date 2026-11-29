import ProSto.Brownian.WienerFullSourceTheorem
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.WienerRecapCanonicalScalar

/-! The Wiener path law for French zero-start Brownian processes and its
realization on a measurable subspace of the original probability space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace ProSto.Brownian

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {B : ℝ≥0 → Ω → Fin d → ℝ} {C : ℝ≥0 → Ω' → Fin d → ℝ}

/-- Both original processes give the same law on the continuous path space,
even when realized on different probability spaces. -/
theorem source_wiener_original_processes_identDistrib
    (hB : IsFrenchSourceBrownian d P B) (h0B : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hC : IsFrenchSourceBrownian d Q C) (h0C : ∀ᵐ ω ∂Q, C 0 ω = 0) :
    ∃ (X : Ω → SourceWienerPath d) (Y : Ω' → SourceWienerPath d),
      Measurable X ∧ Measurable Y ∧ (∀ᵐ ω ∂P, ∀ t, X ω t = B t ω) ∧
      (∀ᵐ ω ∂Q, ∀ t, Y ω t = C t ω) ∧ IdentDistrib X Y P Q := by
  obtain ⟨X, hmX, heX, hX⟩ := sourceBrownian_continuous_path_hasLaw P _ B
    (hB.toIsEnglishSourceBrownian.natural_filtered_of_zero h0B)
  obtain ⟨Y, hmY, heY, hY⟩ := sourceBrownian_continuous_path_hasLaw Q _ C
    (hC.toIsEnglishSourceBrownian.natural_filtered_of_zero h0C)
  exact ⟨X, Y, hmX, hmY, heX, heY, hX.identDistrib hY⟩

/-- Two Brownian motions on the same canonical sample space differ already
at time one, almost surely. -/
theorem source_wiener_distinct_scalar_realizations :
    ∃ B C : ℝ≥0 → SourceWienerPath 1 → ℝ,
      IsBrownianReal B (sourceWienerMeasure 1) ∧ IsBrownianReal C (sourceWienerMeasure 1) ∧
        ∀ᵐ ω ∂sourceWienerMeasure 1, B 1 ω ≠ C 1 ω := by
  let B := wienerRecapCanonicalScalar
  have hB : IsBrownianReal B (sourceWienerMeasure 1) := wienerRecapCanonicalScalar_isBrownian
  have hLaw := hB.toIsPreBrownianReal.hasLaw_eval 1
  have hne : ∀ᵐ x ∂gaussianReal 0 1, x ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      (nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)).measure_singleton (0 : ℝ)
  refine ⟨B, -B, hB, hB.neg, ?_⟩
  filter_upwards [(hLaw.ae_iff (p := fun x => x ≠ 0) (by fun_prop)).2 hne] with ω hω he
  change B 1 ω = -(B 1 ω) at he
  exact hω (by linarith)

/-- The restricted sample space has the trace sigma algebra and the
pullback of P along its inclusion. On this space *every* path is the
original trajectory at *every* time. -/
theorem source_wiener_original_full_measure_restriction
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      (∀ ω ∈ S, Continuous (fun t => B t ω)) ∧
      let ι : S → Ω := Subtype.val
      let P' := P.comap ι
      IsProbabilityMeasure P' ∧ MeasurePreserving ι P' P ∧
        ∃ W : S → SourceWienerPath d, Measurable W ∧
          (∀ (ω : S) t, W ω t = B t ω.val) ∧ HasLaw W (sourceWienerMeasure d) P' := by
  obtain ⟨X, hmX, heX, hX⟩ := sourceBrownian_continuous_path_hasLaw P _ B
    (hB.toIsEnglishSourceBrownian.natural_filtered_of_zero h0)
  obtain ⟨N, hbad, hN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp heX)
  have hgood : ∀ᵐ ω ∂P, ω ∈ Nᶜ := by
    rw [ae_iff]
    simpa using hnull
  have he (ω : Ω) (hω : ω ∈ Nᶜ) : ∀ t, X ω t = B t ω := by
    by_contra h
    exact hω (hbad h)
  have hι : MeasurePreserving (Subtype.val : ↥(Nᶜ : Set Ω) → Ω) (P.comap Subtype.val) P :=
    ⟨measurable_subtype_coe, (map_comap_subtype_coe hN.compl P).trans
      (Measure.restrict_eq_self_of_ae_mem hgood)⟩
  refine ⟨Nᶜ, hN.compl, (mem_ae_iff_prob_eq_one hN.compl).1 hgood, ?_,
    hι.hasLaw.isProbabilityMeasure, hι, X ∘ Subtype.val, hmX.comp measurable_subtype_coe,
    fun ω => he ω.val ω.property, hX.comp hι.hasLaw⟩
  intro ω hω
  exact (X ω).continuous.congr (he ω hω)

/-- Both measures on path space can be arbitrary probability measures. -/
theorem source_wiener_original_finite_marginal_uniqueness (μ ν : Measure (SourceWienerPath d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : ∀ (n : ℕ) (u : Fin n → ℝ≥0),
      μ.map (fun w i => w (u i)) = ν.map (fun w i => w (u i))) : μ = ν := by
  apply sourceWiener_measure_ext_positive
  intro I
  let e := Fintype.equivFin I
  let u := fun i => ((e.symm i).val).val
  let perm := fun (v : Fin (Fintype.card I) → Fin d → ℝ) (i : I) => v (e i)
  have hperm : Measurable perm := Measurable.of_eval fun i => measurable_pi_apply (e i)
  have heval : Measurable (fun (w : SourceWienerPath d) i => w (u i)) :=
    Measurable.of_eval fun i => sourceWienerEvaluation_measurable d (u i)
  have h := congrArg (Measure.map perm) (hm _ u)
  rw [Measure.map_map hperm heval, Measure.map_map hperm heval] at h
  simpa [perm, Function.comp_def, u, sourceWienerEvaluation] using h

/-- Source transfer with all three expectations, for any bounded measurable
path test, including each bounded cylindrical test. -/
theorem source_wiener_original_three_integrals
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (Φ : SourceWienerPath d → ℝ) (hΦ : Measurable Φ) (M : ℝ) (hb : ∀ w, |Φ w| ≤ M) :
    ∃ X : Ω → SourceWienerPath d, Measurable X ∧ (∀ᵐ ω ∂P, ∀ t, X ω t = B t ω) ∧
      Integrable (Φ ∘ X) P ∧ Integrable Φ (sourceWienerMeasure d) ∧
      (∫ ω, Φ (X ω) ∂P) = ∫ w, Φ w ∂sourceWienerMeasure d ∧
      (∫ w, Φ w ∂sourceWienerMeasure d) =
        ∫ w, Φ ⟨fun t => sourceWienerEvaluation d t w, w.continuous⟩ ∂sourceWienerMeasure d := by
  obtain ⟨_, _, _, X, hmX, heX, _, hI, hJ, he⟩ := wiener_full_source_theorem P _ B
    (hB.toIsEnglishSourceBrownian.natural_filtered_of_zero h0) Φ hΦ M hb
  exact ⟨X, hmX, heX, hJ, hI, he, rfl⟩

/-- Finite-dimensional transfer on the original time sections. -/
theorem source_wiener_original_cylindrical_transfer {n : ℕ}
    (hB : IsFrenchSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (u : Fin n → ℝ≥0) (φ : (Fin n → Fin d → ℝ) → ℝ) (hφ : Measurable φ)
    (M : ℝ) (hb : ∀ x, |φ x| ≤ M) :
    Integrable (fun ω => φ (fun i => B (u i) ω)) P ∧
    Integrable (fun w : SourceWienerPath d => φ (fun i => w (u i))) (sourceWienerMeasure d) ∧
    (∫ ω, φ (fun i => B (u i) ω) ∂P) =
      ∫ w, φ (fun i => w (u i)) ∂sourceWienerMeasure d :=
  sourceWiener_bounded_cylindrical_transfer P _ B
    (hB.toIsEnglishSourceBrownian.natural_filtered_of_zero h0) u φ hφ M hb

/-- The stated cylinder generator, evaluation maps and compact-open Borel space. -/
theorem source_wiener_borel_and_evaluations (d : ℕ) :
    MeasurableSpace.generateFrom (sourceWienerFiniteCylinders d) = borel (SourceWienerPath d) ∧
    (∀ t (w : SourceWienerPath d), sourceWienerEvaluation d t w = w t) ∧
    (∀ t, Measurable (sourceWienerEvaluation d t)) :=
  ⟨(sourceWiener_finite_cylinders_generate d).trans BorelSpace.measurable_eq, fun _ _ => rfl,
    sourceWienerEvaluation_measurable d⟩

/-- The unique specified law with the real transition density written as
the product over successively augmented positions and times. -/
theorem source_wiener_unique_heat_specification (d : ℕ) :
    (∃! μ : Measure (SourceWienerPath d), IsProbabilityMeasure μ ∧
      SourceWienerRectangleSpecification d μ) ∧
    (∀ (n : ℕ), 0 < n → ∀ (u : Fin n → ℝ≥0), StrictMono u → (∀ i, 0 < u i) →
      ∀ D : Fin n → Set (Fin d → ℝ), (∀ i, MeasurableSet (D i)) →
        (sourceWienerMeasure d).real {w | ∀ i, w (u i) ∈ D i} =
          ∫ x in univ.pi D, ∏ i : Fin n, sourceWienerHeatKernel d
            (sourceWienerAugmentedTimes u i.succ - sourceWienerAugmentedTimes u i.castSucc)
            (sourceWienerAugmentedPositions x i.succ - sourceWienerAugmentedPositions x i.castSucc)
            ∂volume) ∧
    (∀ (t : ℝ≥0) (x : Fin d → ℝ), sourceWienerHeatKernel d t x =
      Real.exp (-(∑ i, (x i)^2)/(2*t))/(Real.sqrt (2*Real.pi*t))^d) :=
  ⟨sourceWienerMeasure_exists_unique d, sourceWienerMeasure_specification d, fun _ _ => rfl⟩

/-- The actual coordinate process on Wiener space satisfies the French
definition, has almost surely zero initial value, and is naturally filtered. -/
theorem source_wiener_coordinate_process (d : ℕ) :
    IsFrenchSourceBrownian d (sourceWienerMeasure d) (sourceWienerEvaluation d) ∧
      (∀ᵐ w ∂sourceWienerMeasure d, w 0 = 0) ∧
      IsSourceFilteredBrownian d (sourceWienerMeasure d) (sourceWienerFiltration d)
        (sourceWienerEvaluation d) :=
  ⟨(sourceWiener_canonical_Brownian d).isFrenchSourceBrownian,
    sourceWienerEvaluation_zero_ae d, sourceWiener_canonical_Brownian d⟩

end ProSto.Brownian
