import ProSto.Markov.SourceRecurrentExcursionRenewal
import ProSto.Markov.SourceReflectedWalkClassification

/-! Recurrent excursion decomposition and the integrability threshold for its lengths. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- For a recurrent root the actual trajectory almost surely has infinitely many
successive excursions. All finite rectangles of their records factor with one law. -/
theorem ergodic_recurrent_excursion_records (S : SourceMarkovProcess Ω E) (x : E)
    (hs : S.initialLaw = constructCmPointInitialLaw x) (hr : sourceStateRecurrent S.transition S.transition_row_sum x) :
    (∀ᵐ ω ∂S.measure, let w := S.trajectory ω
      let T := fun n => singletonReturnNat x n w
      T 0 = 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧
        ∀ k, isRootedExcursion w x (T k) (T (k+1))) ∧
    let ν := rootedExcursionLaw S.transition S.transition_row_sum x
    ν (excursionReturns x) = 1 ∧
    ∀ (B : List (Set (ℕ → E))), (∀ b ∈ B, MeasurableSet b) → ∀ C, MeasurableSet C →
      S.measure (S.trajectory ⁻¹' observedExcursionTests x B C) = (B.map fun b => ν b).prod * ν C := by
  refine ⟨?_, recurrent_excursion_iid S x hs hr⟩
  filter_upwards [recurrent_excursion_epochs S x hs hr] with ω hω
  exact ⟨hω.1,hω.2.1,hω.2.1.tendsto_atTop,fun k => (hω.2.2 k).2.1⟩

/-- Each length has finite ordinary first moment exactly for a positive recurrent root. -/
theorem ergodic_excursion_length_integrable_iff (S : SourceMarkovProcess Ω E) (x : E)
    (hs : S.initialLaw = constructCmPointInitialLaw x) (hr : sourceStateRecurrent S.transition S.transition_row_sum x)
    (k : ℕ) :
    (∫⁻ ω, (singletonReturnGap x k (S.trajectory ω) : ℝ≥0∞) ∂S.measure) =
        canonicalMeanReturnTime S.transition S.transition_row_sum x ∧
    (Integrable (fun ω => (singletonReturnGap x k (S.trajectory ω) : ℝ)) S.measure ↔
        chapterPositiveRecurrent S.transition S.transition_row_sum x) := by
  let P := (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure
  have hmap : S.measure.map S.trajectory = P :=
    sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x
      (by rw [hs]; funext z; by_cases h : z=x <;> simp [constructCmPointInitialLaw,h]) rfl
  have hd := (singletonReturnGap_identDistrib S.transition S.transition_row_sum x hr k).comp
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)))
  have hM : Measurable (fun w => (singletonReturnGap x k w : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (singletonReturnGap_measurable x k)
  have he : (∫⁻ ω, (singletonReturnGap x k (S.trajectory ω) : ℝ≥0∞) ∂S.measure) =
        canonicalMeanReturnTime S.transition S.transition_row_sum x := by
    rw [← lintegral_map hM S.measurable_trajectory,hmap]
    exact hd.lintegral_eq.trans (singletonReturnGap_lintegral_eq_meanReturn _ _ x hr)
  refine ⟨he,?_⟩
  rw [(recurrent_finite_infinite_mean_cases _ _ x hr).1]
  have hmeas := (singletonReturnGapReal_measurable x k).comp S.measurable_trajectory
  have hp : ∀ᵐ ω ∂S.measure, 0 ≤ (singletonReturnGap x k (S.trajectory ω) : ℝ) :=
    ae_of_all _ (fun _ => Nat.cast_nonneg _)
  rw [← he]
  constructor
  · intro hi
    simpa only [ENNReal.ofReal_natCast] using (hasFiniteIntegral_iff_ofReal hp).mp hi.hasFiniteIntegral
  · intro hi
    exact ⟨hmeas.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr
      (by simpa only [ENNReal.ofReal_natCast] using hi)⟩

/-- A path that always takes the allowed upward edge need not return at all,
even for an inward-biased reflected chain whose root is positive recurrent. -/
theorem ergodic_excursion_every_path_counterexample :
    let p : ℝ≥0 := 1/3
    let K := reflectedWalkKernel p
    let hr := (reflected_walk_transition p (by norm_num) (by norm_num)).1
    chapterPositiveRecurrent K hr 0 ∧
    ∃ w : ℕ → ℕ, w 0 = 0 ∧ (∀ n, 0 < K (w n) (w (n+1))) ∧ actualFirstReturn 0 w = none := by
  intro p K hr
  have hp : 0 < p := by norm_num [p]
  have h1 : p < 1 := by norm_num [p]
  refine ⟨(reflected_walk_foster_drift p hp h1 (by norm_num [p])).2.2.2 0,
    id,rfl,fun n => ?_,?_⟩
  · change 0 < reflectedWalkKernel p n (n+1)
    rw [(reflected_walk_transition p hp h1).2.1 n |>.1]
    exact ENNReal.coe_pos.mpr hp
  · simp [actualFirstReturn]

end ProSto.Markov
