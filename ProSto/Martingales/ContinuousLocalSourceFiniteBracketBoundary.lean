import ProSto.Martingales.ContinuousLocalSourceStoppedBrownian

/-! The missing divergence-event boundary, for actual Brownian motion
stopped at time one. The intrinsic bracket candidate has finite limit one;
the ratio converges to the actual nondegenerate terminal Brownian value.
General bracket existence/uniqueness and the French SLLN remain separate. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

variable {Ω : Type*} (B : ℝ≥0 → Ω → Fin 1 → ℝ)

lemma continuousSourceStoppedBrownian_ratio_eventually (ω : Ω) :
    (fun t : ℝ≥0 => continuousSourceStoppedBrownian B 1 t ω /
      continuousSourceStoppedBrownianClock 1 t ω) =ᶠ[atTop] (fun _ => B 1 ω 0) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  simp [continuousSourceStoppedBrownian,continuousSourceStoppedBrownianClock,min_eq_right ht]

lemma continuousSourceStoppedBrownian_ratio_limit (ω : Ω) :
    Tendsto (fun t : ℝ≥0 => continuousSourceStoppedBrownian B 1 t ω /
      continuousSourceStoppedBrownianClock 1 t ω) atTop (𝓝 (B 1 ω 0)) :=
  tendsto_const_nhds.congr' (continuousSourceStoppedBrownian_ratio_eventually B ω).symm

lemma continuousSourceStoppedBrownian_ratio_zero_iff (ω : Ω) :
    Tendsto (fun t : ℝ≥0 => continuousSourceStoppedBrownian B 1 t ω /
      continuousSourceStoppedBrownianClock 1 t ω) atTop (𝓝 0) ↔ B 1 ω 0=0 := by
  constructor
  · intro h
    exact tendsto_nhds_unique (continuousSourceStoppedBrownian_ratio_limit B ω) h
  · intro h
    simpa only [h] using continuousSourceStoppedBrownian_ratio_limit B ω

lemma continuousSourceStoppedBrownian_clock_limit (ω : Ω) :
    Tendsto (fun t : ℝ≥0 => continuousSourceStoppedBrownianClock 1 t ω) atTop (𝓝 1) := by
  have he : (fun t : ℝ≥0 => continuousSourceStoppedBrownianClock 1 t ω) =ᶠ[atTop]
      (fun _ => (1 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    simp [continuousSourceStoppedBrownianClock,min_eq_right ht]
  exact tendsto_const_nhds.congr' he.symm

lemma continuousSourceStoppedBrownian_clock_not_diverges (ω : Ω) :
    ¬ sourceContinuousBracketDiverges (continuousSourceStoppedBrownianClock (Ω := Ω) 1) ω := by
  intro h
  have ht := (tendsto_atTop.mp h) 2
  have he := (tendsto_order.mp (continuousSourceStoppedBrownian_clock_limit (Ω := Ω) ω)).2
    (3/2 : ℝ) (by norm_num)
  obtain ⟨t,ht,he⟩ := (ht.and he).exists
  linarith

variable {B} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ}

lemma continuousSourceBrownian_time_one_ne_zero (hB : IsSourceFilteredBrownian 1 P F B) :
    ∀ᵐ ω ∂P, B 1 ω 0 ≠ 0 := by
  have hS : IsSourceFilteredBrownianFromStart 1 P F B :=
    ⟨hB.adapted,hB.continuous_ae,hB.increment_law,hB.increment_indep⟩
  have hl : HasLaw (fun ω => B 1 ω 0) (gaussianReal 0 1) P := by
    have hi := hS.coordinate_increment_law 0 1 bot_le 0
    simp only [tsub_zero] at hi
    apply hi.congr
    filter_upwards [hB.zero_ae] with ω hω
    simp [hω]
  have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hn : ∀ᵐ x ∂gaussianReal 0 (1 : ℝ≥0), x ≠ 0 := Measure.ae_ne _ _
  exact (hl.measurePreserving ((measurable_pi_apply 0).comp
    ((hB.adapted 1).mono (F.le 1) le_rfl))).quasiMeasurePreserving.ae hn

/-- A genuine original filtered Brownian model gives almost-sure failure
of the unqualified ratio assertion, with the displayed finite intrinsic
bracket clock. This theorem does not identify every source local bracket. -/
theorem continuousSourceStoppedBrownian_intrinsic_finite_bracket_boundary
    (hB : IsSourceFilteredBrownian 1 P F B) :
    IsSourceContinuousLocalMartingale F P (continuousSourceStoppedBrownian B 1) ∧
    IsSourceContinuousBracket F P (continuousSourceStoppedBrownian B 1)
      (continuousSourceStoppedBrownianClock 1) ∧
    (∀ ω : Ω, Tendsto (fun t => continuousSourceStoppedBrownianClock 1 t ω) atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂P, ¬ Tendsto (fun t => continuousSourceStoppedBrownian B 1 t ω /
      continuousSourceStoppedBrownianClock 1 t ω) atTop (𝓝 0)) := by
  refine ⟨continuousSourceStoppedBrownian_isLocal hB 1,
    continuousSourceStoppedBrownian_intrinsic_bracket hB 1,
    continuousSourceStoppedBrownian_clock_limit,?_⟩
  filter_upwards [continuousSourceBrownian_time_one_ne_zero hB] with ω hω
  exact (continuousSourceStoppedBrownian_ratio_zero_iff B ω).not.mpr hω

end
end ProSto.Martingales
