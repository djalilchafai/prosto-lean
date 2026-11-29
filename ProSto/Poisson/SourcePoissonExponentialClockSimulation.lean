import ProSto.Poisson.SourceArrivalCountDisplays
import ProSto.Poisson.ExponentialLawFromSurvival
import ProSto.Poisson.ExponentialMemorylessnessForward
import ProSto.Poisson.SourceBernoulliJumpClock

/-!
# The simple Poisson process as counting process of i.i.d. exponential clocks

Source: `ch-poisson.tex`, lines 268–277 (definition of `T_n` and `N_t` from i.i.d.
`Exp(λ)` durations, values in `ℝ_+` and `ℕ`) and the caption lines 492–494 of the figure
`fi:pps` (trajectory simulation `cumsum(-log(rand(1,n))/lambda)`).
Waits are indexed from zero (`E i` is the source `E_{i+1}`), as in
`ProSto.Poisson.SourcePoissonCountingMap`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

/-- The literal source counting variable `N_t = sup {n ≥ 0 : T_n ≤ t}`, a priori in
`ℕ ∪ {∞}` (no junk value). -/
def sourcePoissonLiteralCount (w : ℕ → ℝ) (t : ℝ) : ℕ∞ :=
  sSup ((fun n : ℕ => (n : ℕ∞)) '' {n : ℕ | sourcePoissonArrival w n ≤ t})

theorem sourcePoissonLiteralCount_eq (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (h : SourcePoissonArrivalCountIdentities w) :
    sourcePoissonLiteralCount w t = (sourcePoissonCount w t : ℕ∞) := by
  obtain ⟨_, _, hmono, _, _, _, hrest⟩ := h
  obtain ⟨⟨hle, hlt⟩, _⟩ := hrest t ht
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨n, hn, rfl⟩
    apply Nat.cast_le.mpr
    by_contra hc
    push Not at hc
    have := hmono.monotone (show sourcePoissonCount w t + 1 ≤ n by omega)
    simp only [Set.mem_setOf_eq] at hn
    linarith
  · exact le_sSup ⟨_, hle, rfl⟩

/-- Lines 268–277: for i.i.d. `Exp(λ)` durations (`λ > 0`), `T_0 = 0`, `T_n = E_1 + ⋯ + E_n`
are random variables with values in `ℝ_+` (almost surely), and the literal
`N_t = sup {n ≥ 0 : T_n ≤ t}` (a priori in `ℕ ∪ {∞}`) is almost surely, simultaneously for all
`t ≥ 0`, a natural number, equal to the measurable counting map; in particular each `N_t` is a
random variable. -/
theorem source_poisson_clock_and_count_values {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hE : ∀ i, Measurable (E i)) (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P)
    (hind : iIndepFun E P) :
    (∀ ω, sourcePoissonArrival (fun i => E i ω) 0 = 0) ∧
    (∀ n ω, sourcePoissonArrival (fun i => E i ω) n = ∑ i ∈ Finset.range n, E i ω) ∧
    (∀ n, Measurable fun ω => sourcePoissonArrival (fun i => E i ω) n) ∧
    (∀ᵐ ω ∂P, ∀ n, 0 ≤ sourcePoissonArrival (fun i => E i ω) n) ∧
    (∀ t, Measurable fun ω => sourcePoissonCount (fun i => E i ω) t) ∧
    (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → sourcePoissonLiteralCount (fun i => E i ω) t =
      (sourcePoissonCount (fun i => E i ω) t : ℕ∞)) ∧
    (∀ t, 0 ≤ t → AEMeasurable (fun ω => sourcePoissonLiteralCount (fun i => E i ω) t) P) := by
  have hgood := source_poisson_iid_count_displays P E rate hr hlaw hind
  have hmeasA : ∀ n, Measurable fun ω => sourcePoissonArrival (fun i => E i ω) n := fun n =>
    (measurable_sourcePoissonArrival n).comp (measurable_pi_iff.2 hE)
  have hmeasN : ∀ t, Measurable fun ω => sourcePoissonCount (fun i => E i ω) t := fun t =>
    (measurable_sourcePoissonCount t).comp (measurable_pi_iff.2 hE)
  have hlit : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → sourcePoissonLiteralCount (fun i => E i ω) t =
      (sourcePoissonCount (fun i => E i ω) t : ℕ∞) := by
    filter_upwards [hgood] with ω hω t ht
    exact sourcePoissonLiteralCount_eq _ t ht hω
  refine ⟨fun ω => by simp [sourcePoissonArrival], fun n ω => rfl, hmeasA, ?_, hmeasN, hlit,
    fun t ht => ?_⟩
  · filter_upwards [hgood] with ω hω n
    obtain ⟨h0, _, hmono, _⟩ := hω
    exact h0 ▸ hmono.monotone (Nat.zero_le n)
  · refine ((measurable_of_countable (fun k : ℕ => (k : ℕ∞))).comp (hmeasN t)).aemeasurable.congr ?_
    filter_upwards [hlit] with ω hω
    exact (hω t ht).symm

/-- `-log(U)/λ` has law `Exp(λ)` when `U` is uniform on `[0,1]`. -/
theorem source_neg_log_uniform_exponential (rate : ℝ) (hr : 0 < rate) :
    (volume.restrict (Icc (0 : ℝ) 1)).map (fun u => -Real.log u / rate) = expMeasure rate := by
  have hf : Measurable (fun u : ℝ => -Real.log u / rate) :=
    (Real.measurable_log.neg).div_const rate
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  haveI : IsProbabilityMeasure ((volume.restrict (Icc (0 : ℝ) 1)).map
      (fun u => -Real.log u / rate)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  refine ExponentialLawFromSurvival.eq_expMeasure_of_survival_tails _ ?_ rate hr ?_
  · rw [Measure.map_apply hf measurableSet_Iio, Measure.restrict_apply (hf measurableSet_Iio)]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Icc,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h hu0 hu1
    have : Real.log u ≤ 0 := Real.log_nonpos hu0 hu1
    have : 0 ≤ -Real.log u / rate := div_nonneg (by linarith) hr.le
    linarith
  · intro t ht
    rw [ExponentialMemorylessnessForward.expMeasure_tail hr ht,
      Measure.map_apply hf measurableSet_Ioi, Measure.restrict_apply (hf measurableSet_Ioi)]
    have hexp1 : Real.exp (-(rate * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hset : (fun u => -Real.log u / rate) ⁻¹' Ioi t ∩ Icc 0 1 = Ioo 0 (Real.exp (-(rate * t))) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioo]
      constructor
      · rintro ⟨h, hu0, hu1⟩
        rcases hu0.lt_or_eq with hu0 | hu0
        · refine ⟨hu0, ?_⟩
          rw [lt_div_iff₀ hr] at h
          rw [← Real.log_lt_iff_lt_exp hu0]
          linarith
        · subst hu0
          simp at h
          linarith
      · rintro ⟨hu0, hu1⟩
        refine ⟨?_, hu0.le, hu1.le.trans hexp1⟩
        rw [lt_div_iff₀ hr]
        rw [← Real.log_lt_iff_lt_exp hu0] at hu1
        linarith
    rw [hset, Real.volume_Ioo, sub_zero]

/-- Lines 492–494 (caption of `fi:pps`): simulating a trajectory by
`cumsum(-log(rand(1,n))/lambda)` is correct: if `U_1, U_2, …` are i.i.d. uniform on `[0,1]`,
then `E_i = -log(U_i)/λ` are i.i.d. `Exp(λ)`, their cumulative sums are the jump times `T_n`,
and almost surely the counting process built on them has all the source counting identities
(definition of the Poisson process as a counting process). -/
theorem source_poisson_trajectory_simulation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (hU : ∀ i, Measurable (U i))
    (hUlaw : ∀ i, P.map (U i) = volume.restrict (Icc (0 : ℝ) 1)) (hUind : iIndepFun U P)
    (rate : ℝ) (hr : 0 < rate) :
    (∀ i, HasLaw (fun ω => -Real.log (U i ω) / rate) (expMeasure rate) P) ∧
    iIndepFun (fun i ω => -Real.log (U i ω) / rate) P ∧
    (∀ n ω, sourcePoissonArrival (fun i => -Real.log (U i ω) / rate) n =
      ∑ i ∈ Finset.range n, -Real.log (U i ω) / rate) ∧
    ∀ᵐ ω ∂P, SourcePoissonArrivalCountIdentities (fun i => -Real.log (U i ω) / rate) := by
  have hf : Measurable (fun u : ℝ => -Real.log u / rate) :=
    (Real.measurable_log.neg).div_const rate
  have hlaw : ∀ i, HasLaw (fun ω => -Real.log (U i ω) / rate) (expMeasure rate) P := by
    intro i
    refine ⟨(hf.comp (hU i)).aemeasurable, ?_⟩
    change P.map ((fun u : ℝ => -Real.log u / rate) ∘ U i) = _
    rw [← Measure.map_map hf (hU i), hUlaw i, source_neg_log_uniform_exponential rate hr]
  have hind : iIndepFun (fun i ω => -Real.log (U i ω) / rate) P :=
    hUind.comp (fun _ u => -Real.log u / rate) (fun _ => hf)
  exact ⟨hlaw, hind, fun n ω => rfl,
    source_poisson_iid_count_displays P (fun i ω => -Real.log (U i ω) / rate) rate hr hlaw hind⟩

/-- Lines 268–277 (whole sentence group): the Bernoulli process of parameter `p` is the
counting process of tops spaced by i.i.d. `Geo_{ℕ*}(p)` durations, and the simple Poisson
process is the counting process of tops spaced by i.i.d. `Exp(λ)` durations, with `T_n ∈ ℝ_+`
and `N_t ∈ ℕ` (almost surely, the literal sup being finite). -/
theorem source_bernoulli_poisson_counting_processes {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} (M : SourceBernoulliModel P p)
    (hp : 0 < p) (hp1 : p ≤ 1) (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hE : ∀ i, Measurable (E i)) (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P)
    (hind : iIndepFun E P) :
    -- Bernoulli: counting process of i.i.d. geometric gaps
    (iIndepFun (fun i => M.E (i + 1)) P ∧
      (∀ n, 1 ≤ n → P.map (M.E n) = (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞))) ∧
      (∀ n ω, M.T n ω = ∑ i ∈ Finset.range n, M.E (i + 1) ω) ∧
      (∀ᵐ ω ∂P, ∀ n, ((M.B n ω : ℕ) : ℝ≥0∞) =
        ∑' m : ℕ, (if M.T (m + 1) ω ≤ n then (1 : ℝ≥0∞) else 0))) ∧
    -- Poisson: counting process of i.i.d. exponential gaps, values in `ℝ_+` and `ℕ`
    ((∀ᵐ ω ∂P, ∀ n, 0 ≤ sourcePoissonArrival (fun i => E i ω) n) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ t → sourcePoissonLiteralCount (fun i => E i ω) t =
        (sourcePoissonCount (fun i => E i ω) t : ℕ∞)) ∧
      ∀ᵐ ω ∂P, SourcePoissonArrivalCountIdentities (fun i => E i ω)) := by
  have hB := source_bernoulli_counting_process_of_geometric_gaps M hp hp1
  have hN := source_poisson_clock_and_count_values P E rate hr hE hlaw hind
  exact ⟨⟨hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.2⟩,
    ⟨hN.2.2.2.1, hN.2.2.2.2.2.1, source_poisson_iid_count_displays P E rate hr hlaw hind⟩⟩

end ProSto.Poisson
