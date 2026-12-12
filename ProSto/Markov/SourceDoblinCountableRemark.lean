import ProSto.Markov.CvAperExpFiniFullSourceTheorem
import ProSto.Markov.SourceMeasureTotalVariationContraction
import ProSto.Markov.InvariantProbabilityPositiveRecurrence
import ProSto.Markov.SourcePositiveAndNullExamples

/-! Remark `doblin` (Critère de Doblin), ch-markov.tex lines 3884–3891, on a
countable state space: a Doblin minorization `P^r(x,y) ≥ εν(y) > 0` gives
exponential convergence to equilibrium, uniformly in the initial law, as in
`th:cv-aper-exp-fini`. The proof is the independent coupling of the finite
case, hitting a single point `(z,z)` with `C((x,y),(z,z)) ≥ (εν(z))²`, plus
the countable Markov contraction for the remainder `n mod r`. -/
open MeasureTheory Classical Filter ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω Ω' : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E] [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] in
theorem sourceKernelLawMeasure_dirac_row_countable (K : E → E → ℝ≥0∞) (x : E) (n : ℕ) :
    sourceKernelLawMeasure K (Measure.dirac x) n = transitionRowMeasure (countableKernelPower K n) x := by
  apply Measure.ext_of_singleton
  intro y
  rw [sourceKernelLawMeasure_singleton, source_transitionRowMeasure_singleton, tsum_eq_single x]
  · simp
  · intro w hw
    simp [hw, Ne.symm hw]

/-- Meeting-time tail of two independent copies when every row charges one
fixed point `z` with mass at least `δ`. -/
theorem independentMeeting_pointMinorized_tail_bound (S : SourceMarkovProcess Ω E)
    (R : SourceMarkovProcess Ω' E) (hK : R.transition = S.transition)
    (z : E) (δ : ℝ≥0∞) (hδ : ∀ x, δ ≤ S.transition x z) (n : ℕ) :
    (S.measure.prod R.measure) {ω | (n : WithTop ℕ) < independentMeetingTime S R ω} ≤ (1 - δ ^ 2) ^ n := by
  let P := independentProductSourceProcess S R hK
  have hp : ∀ a, δ ^ 2 ≤ P.transition a (z, z) := by
    intro a
    change δ ^ 2 ≤ S.transition a.1 z * S.transition a.2 z
    simpa only [pow_two] using mul_le_mul' (hδ a.1) (hδ a.2)
  have hh := sourceMarkov_uniformPoint_tail_bound P (z, z) (δ ^ 2) hp n
  apply le_trans (measure_mono ?_) hh
  intro ω hω
  change (n : WithTop ℕ) < sourcePathFirstHit {(z, z)} (independentProductTrajectory S R ω)
  rw [sourcePathFirstHit_survival]
  change (n : WithTop ℕ) < sourcePathFirstHit couplingDiagonal (independentProductTrajectory S R ω) at hω
  rw [sourcePathFirstHit_survival] at hω
  rintro ⟨j, hj, hpoint⟩
  apply hω
  refine ⟨j, hj, ?_⟩
  rw [Set.mem_singleton_iff] at hpoint
  rw [hpoint]
  rfl

/-- Point-minorized geometric total-variation bound for kernel laws. -/
theorem sourceKernelLawMeasure_pointMinorized_geometric_bound (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (z : E) (δ : ℝ≥0∞) (hδ : ∀ x, δ ≤ K x z)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ) (hInv : InvariantENNWeight K (fun x => μ {x}))
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (n : ℕ) :
    sourceTotalVariation (sourceKernelLawMeasure K ν n) μ ≤ ((1 - δ ^ 2) ^ n).toReal := by
  let S := sourceMarkovProcess_from_initial_kernel (fun x => ν {x}) (probabilityMeasure_atom_sum ν hν) K hK
  let R := sourceMarkovProcess_from_initial_kernel (fun x => μ {x}) (probabilityMeasure_atom_sum μ hμ) K hK
  have hRS : R.transition = S.transition :=
    (show R.transition = K from rfl).trans (show S.transition = K from rfl).symm
  have hs := sourceMarkov_timeLaw_eq_kernelLawMeasure S ν (fun _ => rfl) n
  have hr := sourceMarkov_timeLaw_eq_kernelLawMeasure R μ (fun _ => rfl) n
  change Measure.map (fun ω => S.trajectory ω n) S.measure = sourceKernelLawMeasure K ν n at hs
  change Measure.map (fun ω => R.trajectory ω n) R.measure = sourceKernelLawMeasure K μ n at hr
  rw [sourceKernelLawMeasure_invariant K μ hInv n] at hr
  have ht := independentMeeting_totalVariation_bound S R hRS n
  rw [hs, hr] at ht
  have hg := independentMeeting_pointMinorized_tail_bound S R hRS z δ hδ n
  have hb : (1 - δ ^ 2) ^ n ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact pow_le_one₀ bot_le tsub_le_self
  exact ht.trans (ENNReal.toReal_mono hb hg)

/-- Remark `doblin`: for an irreducible positive recurrent aperiodic kernel on a
countable space, with a law `ν`, `ε>0`, `r≥1` such that
`P^r(x,y) ≥ εν(y) > 0` for all `x,y`, there is an invariant law, and there is a
rate `ρ<1` with `d_VT(ηP^n, μ) ≤ ρ^{⌊n/r⌋}` for every invariant law `μ`, every
initial law `η` and every `n` (in particular for `η=δ_x`, uniformly in `x`),
hence exponential convergence to equilibrium as in `th:cv-aper-exp-fini`. -/
theorem source_doblin_countable_remark (K : E → E → ℝ) (hk : ∀ x y, 0 ≤ K x y)
    (hr : ∀ x, ∑' y, K x y = 1)
    (_hirr : ∀ u v, sourceKernelLeads (realKernelENN K) u v)
    (hpos : ∀ x, chapterPositiveRecurrent (realKernelENN K) (sourcePeriodENN_rows K hk hr) x)
    (_haper : ∀ x, sourceKernelPeriod K x = 1)
    (ν : Measure E) [IsProbabilityMeasure ν] (ε : ℝ) (hε : 0 < ε) (r : ℕ) (hr1 : 1 ≤ r)
    (hmin : ∀ x y, ε * (ν {y}).toReal ≤ realKernelPower K r x y ∧ 0 < ε * (ν {y}).toReal) :
    (∃ μ : Measure E, IsProbabilityMeasure μ ∧ InvariantENNWeight (realKernelENN K) (fun x => μ {x})) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ μ : Measure E, IsProbabilityMeasure μ → InvariantENNWeight (realKernelENN K) (fun x => μ {x}) →
        (∀ η : Measure E, IsProbabilityMeasure η → ∀ n : ℕ,
          sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) η n) μ ≤ ρ ^ ⌊(n : ℝ) / r⌋₊) ∧
        (∀ x : E, ∀ n : ℕ,
          sourceTotalVariation (transitionRowMeasure (countableKernelPower (realKernelENN K) n) x) μ ≤
            ρ ^ ⌊(n : ℝ) / r⌋₊) ∧
        ∀ η : Measure E, IsProbabilityMeasure η →
          Tendsto (fun n : ℕ => sourceTotalVariation (sourceKernelLawMeasure (realKernelENN K) η n) μ)
            atTop (𝓝 0) := by
  let Q := realKernelENN K
  have hQ : ∀ x, ∑' y, Q x y = 1 := sourcePeriodENN_rows K hk hr
  -- existence of an invariant law
  have hex : ∃ μ : Measure E, IsProbabilityMeasure μ ∧ InvariantENNWeight Q (fun x => μ {x}) := by
    have hirr' : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower Q n u v := _hirr
    have hne : Nonempty E := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
      simp at this
    obtain ⟨x0⟩ := hne
    obtain ⟨w, hw, hsum⟩ := (irreducible_exists_invariantProbability_iff_finite_meanReturn Q hQ hirr').2
      ⟨x0, (hpos x0).2⟩
    refine ⟨Measure.sum (fun y => w y • Measure.dirac y), ⟨?_⟩, ?_⟩
    · rw [Measure.sum_apply _ MeasurableSet.univ]
      simpa using hsum
    · intro y
      simp only [Measure.sum_smul_dirac_singleton]
      exact hw y
  refine ⟨hex, ?_⟩
  obtain ⟨μ0, hμ0, _⟩ := hex
  have hne : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ν Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    simp at this
  obtain ⟨z⟩ := hne
  -- the point lower bound δ = ε ν(z)
  let d : ℝ := ε * (ν {z}).toReal
  have hd0 : 0 < d := (hmin z z).2
  have hd1 : d ≤ 1 := (hmin z z).1.trans ((realKernelPower_bounds_and_convolution_summable K hk hr).1 r z z).2
  let A := countableKernelPower Q r
  have hA : ∀ x, ∑' y, A x y = 1 := sourceKernelPower_row_sum _ hQ r
  have hAz : ∀ x, ENNReal.ofReal d ≤ A x z := by
    intro x
    rw [show A x z = ENNReal.ofReal (realKernelPower K r x z) from
      (ofReal_realKernelPower_eq_countableKernelPower K hk
        (realKernelPower_bounds_and_convolution_summable K hk hr).2 r x z).symm]
    exact ENNReal.ofReal_le_ofReal (hmin x z).1
  let ρ : ℝ := 1 - d ^ 2
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ hd0.le hd1)
  have hρ1 : ρ < 1 := by have := pow_pos hd0 2; dsimp [ρ]; linarith
  have hconv : ((1 - ENNReal.ofReal d ^ 2) ^ (1 : ℕ)).toReal = ρ := by
    rw [pow_one, ← ENNReal.ofReal_pow hd0.le, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (sq_nonneg d), ENNReal.toReal_ofReal hρ0]
  refine ⟨ρ, hρ0, hρ1, ?_⟩
  intro μ hμ hInv
  let := hμ
  have hcim : chapterInvariantMeasure Q μ :=
    ⟨IsProbabilityMeasure.ne_zero μ, fun x => measure_ne_top μ _, hInv⟩
  -- contraction for the remainder
  have hcontr (η : Measure E) (hη : IsProbabilityMeasure η) (i : ℕ) :
      sourceTotalVariation (sourceKernelLawMeasure Q η i) μ ≤ sourceTotalVariation η μ := by
    let := hη
    induction i with
    | zero =>
      have : sourceKernelLawMeasure Q η 0 = η := by
        apply Measure.ext_of_singleton
        intro y
        rw [sourceKernelLawMeasure_singleton, tsum_eq_single y]
        · simp [countableKernelPower]
        · intro w hw
          simp [countableKernelPower, hw]
      rw [this]
    | succ i ih =>
      exact ((source_measure_tv_contraction_steps K hk hr μ η).2.1 hcim i).trans ih
  have hblock (η : Measure E) (hη : IsProbabilityMeasure η) (k : ℕ) :
      sourceTotalVariation (sourceKernelLawMeasure Q η (r * k)) μ ≤ ρ ^ k := by
    have hAi : InvariantENNWeight A (fun x => μ {x}) := invariantENNWeight_kernelPower _ _ hInv r
    have hh := sourceKernelLawMeasure_pointMinorized_geometric_bound A hA z (ENNReal.ofReal d) hAz μ hμ hAi η hη k
    rw [sourceKernelLawMeasure_power_sampled] at hh
    refine hh.trans (le_of_eq ?_)
    rw [ENNReal.toReal_pow, ← hconv, pow_one]
  have hall (η : Measure E) (hη : IsProbabilityMeasure η) (n : ℕ) :
      sourceTotalVariation (sourceKernelLawMeasure Q η n) μ ≤ ρ ^ ⌊(n : ℝ) / r⌋₊ := by
    rw [Nat.floor_div_eq_div n r]
    let η' := sourceKernelLawMeasure Q η (r * (n / r))
    have hη' : IsProbabilityMeasure η' := sourceKernelLawMeasure_probability _ hQ η hη _
    have hc := hcontr η' hη' (n % r)
    rw [sourceKernelLawMeasure_compose] at hc
    have hn : r * (n / r) + n % r = n := Nat.div_add_mod n r
    rw [hn] at hc
    exact hc.trans (hblock η hη (n / r))
  refine ⟨hall, ?_, ?_⟩
  · intro x n
    rw [← sourceKernelLawMeasure_dirac_row_countable]
    exact hall (Measure.dirac x) inferInstance n
  · intro η hη
    have ht : Tendsto (fun n : ℕ => ρ ^ ⌊(n : ℝ) / r⌋₊) atTop (𝓝 0) := by
      simp_rw [Nat.floor_div_eq_div]
      exact finiteKernel_geometric_quotient_tendsto ρ hρ0 hρ1 r (by omega)
    refine squeeze_zero (fun n => ?_) (hall η hη) ht
    let := hη
    have : IsProbabilityMeasure (sourceKernelLawMeasure Q η n) :=
      sourceKernelLawMeasure_probability _ hQ η hη n
    rw [sourceTotalVariation_attained]
    exact abs_nonneg _

end ProSto.Markov
