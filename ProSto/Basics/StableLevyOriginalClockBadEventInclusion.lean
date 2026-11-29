import ProSto.Basics.StableLevyOriginalPathClockComparison

/-! An excessive actual J1 clock-comparison error is contained in three
explicit original events: clock deviation, a terminal-window large mark,
or too many original large marks. The deterministic constants are
explicit; their eventual probabilistic bounds are proved separately. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyOriginalLargeLinearJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T) :=
  stableLevyJ1ProcessTrajectory_measurable _ _ (stableLevyOriginalLargeLinearWalk_measurable X hm μ a ε n) T

theorem stableLevyOriginal_clock_bad_event_inclusion {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (M : ℕ) (C r : ℝ) (hC : |-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ)| ≤ C)
    (hbound : (1+C)*(3 : ℝ)^M*(M : ℝ)*(δ/(T : ℝ)) ≤ r) :
    {ω : SourcePoissonGoodClock × Ω | r < dist (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω)
      (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω.2)} ⊆
      {ω | δ < stableLevyOriginalPoissonClockMaximum n (T+1) ω.1} ∪
      {ω | ω.2 ∈ stableLevyOriginalFiniteWindowBadEvent X a ε n
        (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ))} ∪
      {ω | M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω.2} := by
  intro ω hω
  by_contra hbad
  have hb : ¬δ < stableLevyOriginalPoissonClockMaximum n (T+1) ω.1 ∧
      ω.2 ∉ stableLevyOriginalFiniteWindowBadEvent X a ε n
        (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ)) ∧
      ¬M < stableLevyOriginalRareCount X a ε n (donskerFloorClock n (T+1)+1) ω.2 := by
    simpa only [Set.mem_union,Set.mem_ofPred_eq,not_or,and_assoc] using hbad
  have hh := stableLevyOriginal_path_clock_comparison X μ a ε n hn T hT δ hδ hδ1 ω
    (le_of_not_gt hb.1) hb.2.1
  let A := stableLevyOriginalActiveJumpSet X a ε n (donskerFloorClock n (T+1)+1) T ω.2
  have hcard : A.card ≤ M :=
    (stableLevyOriginalActiveJumpSet_card_le X a ε n _ T ω.2).trans (le_of_not_gt hb.2.2)
  have hpow : (3 : ℝ)^A.card ≤ (3 : ℝ)^M := pow_le_pow_right₀ (by norm_num) hcard
  have hcardR : (A.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hupper : (1+|-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ)|)*
      (3 : ℝ)^A.card*(A.card : ℝ)*(δ/(T : ℝ)) ≤ (1+C)*(3 : ℝ)^M*(M : ℝ)*(δ/(T : ℝ)) := by
    gcongr
  have hle := hh.trans (hupper.trans hbound)
  exact (not_lt.mpr hle) hω

end ProSto.Basics
