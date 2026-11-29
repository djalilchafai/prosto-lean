import ProSto.Markov.SourceGamblerRuinProbability
import ProSto.Markov.DirichletSourceUniqueness

/-! Comparison at French Markov lines 1309–1310 with the two-barrier game
in the martingale chapter, lines 795–808 and 829–845. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private abbrev fairRuinCoin : ℝ≥0∞ := ENNReal.ofReal (1/2)

private theorem fairRuin_boundary (N : ℕ) (hN : 1 < N) :
    sourceOuterBoundary (ruinWalkKernel fairRuinCoin) (Ioo 0 N) = {0,N} := by
  ext y
  constructor
  · rintro ⟨hout,x,⟨hx,hxN⟩,hxy⟩
    have hne := (ruinWalkKernel_entries fairRuinCoin x hx).2.2.2 y
    have he : y = x+1 ∨ y = x-1 := by
      by_contra! hn
      exact hxy.ne' (hne hn.1 hn.2)
    change ¬ (0 < y ∧ y < N) at hout
    change y = 0 ∨ y = N
    omega
  · rintro (rfl | h)
    · refine ⟨by simp,1,⟨by decide,hN⟩,?_⟩
      norm_num [ruinWalkKernel, fairRuinCoin]
    · subst y
      refine ⟨by simp,N-1,⟨by omega,by omega⟩,?_⟩
      have hk := (ruinWalkKernel_entries fairRuinCoin (N-1) (by omega)).2.1
      rw [show N-1+1 = N by omega] at hk
      rw [hk]
      norm_num [fairRuinCoin]

private theorem fairRuin_average (y : ℕ) (hy : 0 < y) (f : ℕ → ℝ) :
    (∫ z, f z ∂transitionRowMeasure (ruinWalkKernel fairRuinCoin) y) =
      (f (y+1) + f (y-1))/2 := by
  have hhalf : 1-fairRuinCoin = fairRuinCoin := by
    rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      ← ENNReal.ofReal_sub _ (by norm_num : 0 ≤ (1/2:ℝ))]
    norm_num [fairRuinCoin]
  have he : transitionRowMeasure (ruinWalkKernel fairRuinCoin) y =
      fairRuinCoin • Measure.dirac (y+1) + fairRuinCoin • Measure.dirac (y-1) := by
    apply Measure.ext_of_singleton
    intro z
    rw [source_transitionRowMeasure_singleton, Measure.add_apply]
    simp [ruinWalkKernel,hy.ne',hhalf,Measure.smul_apply,
      Set.indicator_apply,eq_comm]
  rw [he, integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul, fairRuinCoin,
    ENNReal.toReal_ofReal (by norm_num : 0 ≤ (1/2:ℝ))]
  ring

/-- In any original realization of the fair game starting with a positive
fortune a, the first of zero and a+b is reached almost surely. Optional
stopping gives probability a/(a+b) for reaching a+b first; continuing after
that win would still result in eventual ruin almost surely. -/
theorem fair_ruin_martingale_two_barrier_comparison {Ω : Type*} [MeasurableSpace Ω]
    (S : SourceMarkovProcess Ω ℕ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hinit : S.initialLaw = constructCmPointInitialLaw a)
    (hK : S.transition = ruinWalkKernel (ENNReal.ofReal (1/2))) :
    let N := a+b
    let T := fun ω => sourcePathFirstHit ({0,N} : Set ℕ) (S.trajectory ω)
    S.measure {ω | ∃ n, S.trajectory ω n = 0} = 1 ∧
      (∀ᵐ ω ∂S.measure, T ω ≠ ⊤) ∧
      S.measure.real {ω | ∃ t : ℕ, T ω = t ∧ S.trajectory ω t = N} =
        (a : ℝ) / N := by
  let := S.probability
  let N := a+b
  let D := Ioo 0 N
  let T := fun ω => sourcePathFirstHit ({0,N} : Set ℕ) (S.trajectory ω)
  let W := {ω | ∃ t : ℕ, T ω = t ∧ S.trajectory ω t = N}
  let f : ℕ → ℕ := fun z => min z N
  have hN : 1 < N := by dsimp [N]; omega
  have hB : sourceOuterBoundary S.transition D = {0,N} := hK ▸ fairRuin_boundary N hN
  have hruin := fair_ruin_original_point_start S a hinit hK
  have hrmeas : MeasurableSet {ω | ∃ n, S.trajectory ω n = 0} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => (measurableSet_singleton 0).preimage
      (sourceMarkovProcess_coordinate_measurable S n)
  have hfinite : ∀ᵐ ω ∂S.measure, T ω ≠ ⊤ := by
    filter_upwards [(mem_ae_iff_prob_eq_one hrmeas).2 hruin] with ω hω
    obtain ⟨n,hn⟩ := hω
    exact fun ht => (sourcePathFirstHit_eq_top_iff _ _).1 ht ⟨n,Or.inl hn⟩
  have hst := sourceMarkovProcess_firstHit_stopping S ({0,N} : Set ℕ)
  have hW : MeasurableSet W := by
    dsimp only [W]
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => ((sourceMarkovProcessFiltration S).le n _ (hst.measurableSet_eq n)).inter
      ((measurableSet_singleton N).preimage (sourceMarkovProcess_coordinate_measurable S n))
  have he := sourceMarkovProcess_bounded_harmonic_exit_expectation S D a
    (Or.inl ⟨ha,by dsimp [N]; omega⟩) hinit (fun z => (f z : ℝ)) N
    (fun z => by simp only [Real.norm_natCast]; exact_mod_cast min_le_right z N)
    (fun y ⟨hy,hyN⟩ => by
      rw [sourceMarkovTransitionAverage, hK, fairRuin_average y hy]
      simp only [f, min_eq_left (show y+1 ≤ N by omega),min_eq_left (show y-1 ≤ N by omega),
        min_eq_left hyN.le, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ y)]
      ring)
    (by rw [hB]; exact hfinite)
  have hev : stoppedValue (fun n ω => (f (S.trajectory ω n) : ℝ)) T =ᵐ[S.measure]
      W.indicator (fun _ => (N : ℝ)) := by
    filter_upwards [hfinite] with ω hω
    cases ht : T ω with
    | top => exact (hω ht).elim
    | coe t =>
      have hval := ((sourcePathFirstHit_eq_coe_iff ({0,N} : Set ℕ) (S.trajectory ω) t).1 ht).1
      have hwin : ω ∈ W ↔ S.trajectory ω t = N := by
        constructor
        · rintro ⟨k,hk,hkN⟩
          have heq : t = k := WithTop.coe_injective (ht.symm.trans hk)
          exact heq ▸ hkN
        · exact fun h => ⟨t,ht,h⟩
      change (f (S.trajectory ω ((T ω).untopA)) : ℝ) = _
      rw [ht]
      change (f (S.trajectory ω t) : ℝ) = _
      rcases hval with h0 | hN'
      · have hw : ω ∉ W := fun hw => (by omega : 0 ≠ N) (h0.symm.trans (hwin.1 hw))
        simp [hw, f, h0]
      · have hh : S.trajectory ω t = N := hN'
        simp [hwin.2 hh, f, hh]
  have hi := he.2
  rw [hB] at hi
  change (∫ ω, stoppedValue _ T ω ∂S.measure) = _ at hi
  rw [integral_congr_ae hev, integral_indicator_const _ hW] at hi
  refine ⟨hruin,hfinite, (eq_div_iff (by exact_mod_cast (show N ≠ 0 by omega))).2 ?_⟩
  change S.measure.real W * (N : ℝ) = a
  simpa [f,min_eq_left (show a ≤ N by dsimp [N]; omega),smul_eq_mul] using hi

end ProSto.Markov
