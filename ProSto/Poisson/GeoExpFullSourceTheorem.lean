import ProSto.Poisson.GeoExpSourceLawConvergence
import ProSto.Poisson.GeoExpSourceFloorInteger

/-!
# Full source geometric/exponential lemma

Source: `ch-poisson.tex:geoexp`. The positive source index n is represented
by array index k=n-1. Counting-law representations transfer the actual weak
limit to arbitrary original random variables; no independence among them is
assumed. The floor/fraction clause is independent of the contraction inputs.
-/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

theorem geoexp_contraction_original_variables
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → unitInterval) (hp0 : ∀ n, (0 : ℝ) < p n) (hp1 : ∀ n, (p n : ℝ) < 1)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    (X : ℕ → Ω → ℕ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, P.map (X n) = (geometricMeasure (p n)).map Nat.succ) :
    Tendsto (fun n : ℕ => (P.map (fun ω => (X n ω : ℝ)/(n+1))).toProbabilityMeasure) atTop
      (𝓝 (sourceExponentialProbabilityLaw rate hrate)) := by
  have he (n : ℕ) : P.map (fun ω => (X n ω : ℝ)/(n+1)) =
      sourceScaledPositiveGeometric (p n) (n+1) := by
    rw [sourceScaledPositiveGeometric_eq_positive_law, ← hlaw n,
      Measure.map_map (by fun_prop) (hX n)]
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  have hp : (fun n : ℕ => (P.map (fun ω => (X n ω : ℝ)/(n+1))).toProbabilityMeasure) =
      fun n : ℕ => (sourceScaledPositiveGeometric (p n) (n+1)).toProbabilityMeasure := by
    funext n
    exact Subtype.ext (he n)
  rw [hp]
  exact geoexp_contraction_source p hp0 hp1 rate hrate hnp

/-- The same limit for the original real-valued realizations of geometric
laws, on an arbitrary common probability space, without independence. -/
theorem geoexp_contraction_original_real_variables
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p : ℕ → unitInterval) (hp0 : ∀ n, (0 : ℝ) < p n) (hp1 : ∀ n, (p n : ℝ) < 1)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate))
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hlaw : ∀ n, P.map (X n) = ((geometricMeasure (p n)).map Nat.succ).map
      (fun k : ℕ => (k : ℝ))) :
    Tendsto (fun n : ℕ => (P.map (fun ω => X n ω/(n+1))).toProbabilityMeasure) atTop
      (𝓝 (sourceExponentialProbabilityLaw rate hrate)) := by
  have he (n : ℕ) : P.map (fun ω => X n ω/(n+1)) =
      sourceScaledPositiveGeometric (p n) (n+1) := by
    have hmap : P.map (fun ω => X n ω/(n+1)) = (P.map (X n)).map
        (fun x : ℝ => x/(n+1)) :=
      (Measure.map_map (μ := P) (g := fun x : ℝ => x/(n+1)) (by fun_prop) (hX n)).symm
    rw [hmap, hlaw n, sourceScaledPositiveGeometric_eq_positive_law,
      Measure.map_map (by fun_prop) (measurable_of_countable _)]
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  have hp : (fun n : ℕ => (P.map (fun ω => X n ω/(n+1))).toProbabilityMeasure) =
      fun n : ℕ => (sourceScaledPositiveGeometric (p n) (n+1)).toProbabilityMeasure := by
    funext n
    exact Subtype.ext (he n)
  rw [hp]
  exact geoexp_contraction_source p hp0 hp1 rate hrate hnp

/-- Both original numbered clauses with independent hypotheses. The first
is the actual weak limit of the scaled positive-integer geometric laws; the
second applies to every original exponential variable on any probability
space, giving full floor/fraction independence and the positive geometric law. -/
theorem geoexp_full_source_theorem :
    (∀ (p : ℕ → unitInterval), (∀ n, (0 : ℝ) < p n) → (∀ n, (p n : ℝ) < 1) →
      ∀ rate : ℝ, ∀ hrate : 0 < rate,
        Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate) →
          Tendsto (fun n : ℕ => (sourceScaledPositiveGeometric (p n) (n+1)).toProbabilityMeasure)
            atTop (𝓝 (sourceExponentialProbabilityLaw rate hrate))) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
      ∀ Y : Ω → ℝ, Measurable Y → ∀ rate : ℝ, ∀ hrate : 0 < rate,
        P.map Y = expMeasure rate →
          ((fun ω => Int.floor (Y ω)) ⟂ᵢ[P] (fun ω => Y ω - (Int.floor (Y ω) : ℝ))) ∧
          ((fun ω => Nat.floor (Y ω)) ⟂ᵢ[P] (fun ω => Y ω - (Nat.floor (Y ω) : ℝ))) ∧
          P.map (fun ω => Nat.floor (Y ω)+1) =
            (geometricMeasure (exponentialFloorGeometricParameter rate hrate)).map Nat.succ ∧
          P.map (fun ω => Int.floor (Y ω)+1) =
            ((geometricMeasure (exponentialFloorGeometricParameter rate hrate)).map Nat.succ).map
              (fun n : ℕ => (n : ℤ))) := by
  constructor
  · intro p hp0 hp1 rate hrate hnp
    exact geoexp_contraction_source p hp0 hp1 rate hrate hnp
  · intro Ω _ P _ Y hY rate hrate hlaw
    exact ⟨geoexp_integer_floor_independent P Y hY rate hrate hlaw,
      floor_fraction_independent_of_exp_law P Y hY rate hrate hlaw,
      one_add_floor_law_geometric_of_exp_law P Y hY rate hrate hlaw,
      geoexp_integer_floor_positive_geometric P Y hY rate hrate hlaw⟩

end ProSto.Poisson
