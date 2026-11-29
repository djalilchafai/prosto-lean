import ProSto.Martingales.SourceFirstHitDoobCounterexample
import ProSto.Martingales.SourceGamblerRuinFairDuration
import ProSto.Martingales.SourceGamblerRuinExitTime
import ProSto.Martingales.SourceLpBoundedMartingales
import ProSto.Martingales.SourceSubmartingaleL1Bounded

/-!
# Non-u.i. counterexample: the fair walk stopped at `1`

Source: `ch-martingales.tex`, example lines 2005–2025.
`M₀ = 0`, `Mₙ = Z₁ + ⋯ + Zₙ` with i.i.d. fair signs (indexed from `0` here:
`Mₙ = ∑_{k<n} ξ k`), `T = inf {n ≥ 0 : Mₙ = 1}`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace ProSto.Martingales

theorem bernoulli_half_eq_simpleWalkSymmetricIncrementLaw :
    bernoulliMeasure (1 : ℝ) (-1) (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) =
      simpleWalkSymmetricIncrementLaw := by
  have h1 : unitInterval.toNNReal (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) = 2⁻¹ := by
    ext; simp [unitInterval.toNNReal]; rfl
  have h2 : unitInterval.toNNReal (unitInterval.symm
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) = 2⁻¹ := by
    ext; simp [unitInterval.toNNReal, unitInterval.symm]; norm_num; rfl
  rw [bernoulliMeasure, h1, h2, simpleWalkSymmetricIncrementLaw]
  congr 1 <;> rw [ENNReal.smul_def] <;> simp

/-- Example lines 2005–2025.  `M` is a square-integrable martingale (for its
natural filtration), `T` is a stopping time, `T < ∞` a.s. and `E(T) = ∞`;
`M_{T∧n} → M_T = 1` a.s. while `E(M_{T∧n}) = 0`; `M^T` is not u.i.; it is
bounded in no `L^p`, `p > 1`; and no integrable variable dominates
`sup_n |M_{T∧n}|`. -/
theorem source_fair_walk_stopped_not_UI {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P) :
    let M := fun n ω => simpleWalkPath ξ n ω + ((0 : ℤ) : ℝ)
    let F := Filtration.natural M
      (fun n => ((simpleWalkPath_measurable ξ hm n).add measurable_const).stronglyMeasurable)
    let T := hittingAfter M {((1 : ℤ) : ℝ)} 0
    Martingale M F P ∧ (∀ n, MemLp (M n) 2 P) ∧ (∀ ω, M 0 ω = 0) ∧ IsStoppingTime F T ∧
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => stoppedProcess M T n ω) atTop (𝓝 1)) ∧
    (∀ n, ∫ ω, stoppedProcess M T n ω ∂P = 0) ∧
    ¬ UniformIntegrable (stoppedProcess M T) 1 P ∧
    (∀ p : ℝ, 1 < p →
      ¬ (⨆ n, ∫⁻ ω, ENNReal.ofReal (|stoppedProcess M T n ω| ^ p) ∂P) < ∞) ∧
    ¬ ∃ g : Ω → ℝ, Integrable g P ∧ ∀ n, ∀ᵐ ω ∂P, |stoppedProcess M T n ω| ≤ g ω := by
  intro M F T
  obtain ⟨hM, hT, _, hET, hdisj⟩ :=
    source_symmetric_integer_walk_first_hit_mean P ξ hm hi hl 0 1 (by norm_num)
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω => by simp [M, simpleWalkPath]
  -- square integrability
  have hL2 (n : ℕ) : MemLp (M n) 2 P := by
    refine MemLp.of_bound (hM.integrable n).aestronglyMeasurable n ?_
    have hb : ∀ k, ∀ᵐ ω ∂P, |ξ k ω| ≤ 1 := fun k => by
      have hs := (simpleWalk_increment_law_properties _ (hl k)).1
      filter_upwards [hs] with ω h
      rcases h with h | h <;> simp [h]
    filter_upwards [ae_all_iff.mpr hb] with ω hω
    simp only [M, simpleWalkPath, Int.cast_zero, add_zero, Real.norm_eq_abs]
    calc |∑ k ∈ Finset.range n, ξ k ω| ≤ ∑ k ∈ Finset.range n, |ξ k ω| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => hω k
      _ = n := by simp
  -- T < ∞ a.s., via the fair gambler's ruin between -a and 1
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlB : ∀ k, HasLaw (ξ k) (bernoulliMeasure 1 (-1) p) P := fun k => by
    rw [bernoulli_half_eq_simpleWalkSymmetricIncrementLaw]; exact hl k
  have hfin : P {ω | T ω = ⊤} = 0 := by
    have hle (a : ℕ) (ha : 0 < a) : P {ω | T ω = ⊤} ≤ ENNReal.ofReal (1 / ((a : ℝ) + 1)) := by
      obtain ⟨_, hfa, _⟩ := source_ruin_geometric_exit_time P ξ hm hi p (by norm_num [p]) hlB
        a 1 ha one_pos
      obtain ⟨_, _, _, _, _, _, _, hsum, hpu, _⟩ :=
        source_ruin_fair_probability_and_duration P ξ hm hi p (by norm_num [p]) hlB a 1 ha one_pos
      set Ta := hittingAfter (simpleWalkPath ξ) {-(a : ℝ), ((1 : ℕ) : ℝ)} 1
      have hsub : {ω | T ω = ⊤} ≤ᵐ[P]
          {ω | stoppedValue (simpleWalkPath ξ) Ta ω = -(a : ℝ)} := by
        filter_upwards [hfa] with ω hω hTω
        rcases hω.2.2 with h | h
        · exact h
        · exfalso
          change T ω = ⊤ at hTω
          rw [hittingAfter_eq_top_iff] at hTω
          apply hTω (Ta ω).untopA (Nat.zero_le _)
          simp only [mem_singleton_iff, M, Int.cast_zero, add_zero, Int.cast_one]
          simpa [stoppedValue] using h
      calc P {ω | T ω = ⊤} ≤ P {ω | stoppedValue (simpleWalkPath ξ) Ta ω = -(a : ℝ)} :=
            measure_mono_ae hsub
        _ = ENNReal.ofReal (P.real {ω | stoppedValue (simpleWalkPath ξ) Ta ω = -(a : ℝ)}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ = ENNReal.ofReal (1 / ((a : ℝ) + 1)) := by
            congr 1
            have : (a : ℝ) / (a + (1 : ℕ)) + 1 / ((a : ℝ) + 1) = 1 := by
              push_cast; field_simp
            push_cast at hpu hsum this
            linarith
    have ht : Tendsto (fun a : ℕ => ENNReal.ofReal (1 / ((a : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine le_antisymm (ge_of_tendsto' ht fun a => ?_) (zero_le)
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp; exact prob_le_one
    · exact hle a h
  have hTfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
    rw [ae_iff]; simpa using hfin
  have hnotUI : ¬ UniformIntegrable (stoppedProcess M T) 1 P := by
    rcases hdisj with h | h
    · exact absurd hTfin h
    · exact h
  -- a.s. limit 1
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => stoppedProcess M T n ω) atTop (𝓝 1) := by
    filter_upwards [hTfin] with ω hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
    have hu : (WithTop.some k).untopA = k :=
      (WithTop.untopA_eq_untop WithTop.coe_ne_top).trans (WithTop.untop_coe k)
    have hmem' : M k ω = 1 := by
      have := hittingAfter_mem_set_of_ne_top (u := M) (s := {((1 : ℤ) : ℝ)}) (n := 0) hω
      change M (T ω).untopA ω ∈ _ at this
      rw [← hk, hu] at this
      simpa using this
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [stoppedProcess_eq_of_ge (by rw [← hk]; exact_mod_cast hn), ← hk, hu]
    simpa using hmem'.symm
  -- expectations of the stopped martingale
  have hExp (n : ℕ) : ∫ ω, stoppedProcess M T n ω ∂P = 0 := by
    have h1 := (hM.submartingale.stoppedProcess hT)
    have h2 := (hM.neg.submartingale.stoppedProcess hT)
    have e1 := submartingale_integral_mono F _ h1 (Nat.zero_le n)
    have e2 := submartingale_integral_mono F _ h2 (Nat.zero_le n)
    have z0 : ∀ ω, stoppedProcess M T 0 ω = 0 := fun ω => by
      simp [stoppedProcess, hM0]
    have z0' : ∀ ω, stoppedProcess (-M) T 0 ω = 0 := fun ω => by
      simp [stoppedProcess, hM0]
    have hneg : ∀ ω, stoppedProcess (-M) T n ω = -stoppedProcess M T n ω := fun ω => rfl
    have i0 : ∫ ω, stoppedProcess M T 0 ω ∂P = 0 := by
      rw [integral_congr_ae (Eventually.of_forall z0)]; simp
    have i0' : ∫ ω, stoppedProcess (-M) T 0 ω ∂P = 0 := by
      rw [integral_congr_ae (Eventually.of_forall z0')]; simp
    have ineg : ∫ ω, stoppedProcess (-M) T n ω ∂P = -∫ ω, stoppedProcess M T n ω ∂P := by
      rw [← integral_neg]; rfl
    linarith
  have hInt (n : ℕ) : Integrable (stoppedProcess M T n) P :=
    (hM.submartingale.stoppedProcess hT).integrable n
  refine ⟨hM, hL2, hM0, hT, hTfin, hET, hconv, hExp, hnotUI, ?_, ?_⟩
  · intro q hq hB
    have hMT : Martingale (stoppedProcess M T) F P := by
      have h1 := hM.submartingale.stoppedProcess hT
      have h2 := hM.neg.submartingale.stoppedProcess hT
      refine martingale_iff.mpr ⟨?_, h1⟩
      have : stoppedProcess (-M) T = -stoppedProcess M T := rfl
      rw [this] at h2
      have h3 := h2.neg
      rwa [neg_neg] at h3
    obtain ⟨L, hSub, _, hAE, _⟩ :=
      martingale_or_positive_submartingale_Lp_bounded_source_with_subcritical F _
        (Or.inl hMT) q hq hB
    obtain ⟨_, _, hL1, hT1⟩ := hSub 1 le_rfl hq
    simp only [ENNReal.ofReal_one] at hL1 hT1
    exact hnotUI ((source_L1_convergence_iff_UI_general _ L hInt
      (memLp_one_iff_integrable.mp hL1) hAE).mp hT1)
  · rintro ⟨g, hg, hdom⟩
    have hlim := tendsto_integral_of_dominated_convergence g
      (fun n => (hInt n).aestronglyMeasurable) hg
      (fun n => (hdom n).mono fun ω h => by simpa [Real.norm_eq_abs] using h) hconv
    have h0 : (0 : ℝ) = ∫ ω, (1 : ℝ) ∂P :=
      tendsto_nhds_unique tendsto_const_nhds (by simpa only [hExp] using hlim)
    simp at h0

end ProSto.Martingales
