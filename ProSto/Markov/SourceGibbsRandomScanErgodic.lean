import ProSto.Markov.SourceGibbsRandomScanRow
import ProSto.Markov.SourceReversibleProposalAcceptance
import ProSto.Markov.SourceMetropolisErgodicConsequences

/-! Acceptance and convergence for the corrected countable-state random-scan sampler. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Appendices
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {F Ω : Type*} [Countable F] [DecidableEq F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace Ω] {d : ℕ} [NeZero d]

theorem gibbs_random_scan_metropolis_convergence (μ : Measure (Fin d → F)) [IsProbabilityMeasure μ]
    (pos : ∀ x, 0 < μ {x}) (q : Fin d → ℝ≥0∞) (sum : ∑' i, q i = 1) (qp : ∀ i, 0 < q i) :
    let R := fun x y => (gibbsRandomScanRow μ q x).real {y}
    let m := fun x => μ.real {x}
    mhHastingsEntry m R = R ∧ RealKernelIrreducible R ∧ (∀ x, sourceKernelPeriod R x = 1) ∧
      (∀ x y, (Finset.univ.filter (fun i => x i ≠ y i)).card ≤ 1 →
        mhAcceptance (m x) (m y) (R x y) (R y x) = 1) ∧
      ∀ (S : SourceMarkovProcess Ω (Fin d → F)), S.transition = realKernelENN R →
        Tendsto (fun n => sourceTotalVariation (S.measure.map (fun ω => S.trajectory ω n)) μ) atTop (𝓝 0) := by
  classical
  intro R m
  obtain ⟨prob,row,db⟩ := gibbs_corrected_resampling_kernel μ pos q sum
  letI (x : Fin d → F) : IsProbabilityMeasure (gibbsRandomScanRow μ q x) := prob x
  have mpos x : 0 < m x := ENNReal.toReal_pos (pos x).ne' (measure_ne_top _ _)
  have nn x y : 0 ≤ R x y := measureReal_nonneg
  have norm x : ∑' y, R x y = 1 := (sourceProbabilityMass_hasSum (gibbsRandomScanRow μ q x)).tsum_eq
  have balance x y : m x * R x y = m y * R y x := by
    simpa only [m,R,Measure.real,ENNReal.toReal_mul] using congrArg ENNReal.toReal (db x y)
  have rv := metropolis_reversible_proposal_fixed m R mpos nn norm balance
  have positiveEdge (x y : Fin d → F) (i : Fin d) (same : ∀ j, j ≠ i → y j = x j) : 0 < R x y := by
    have data := gibbs_original_conditional_coordinate μ pos μ id measurable_id (by simp) i x
    have mem := (data.1 y).mpr same
    have ce : 0 < gibbsConditionalCoordinate μ i x {y i} := by
      rw [data.2.2.2.2];exact ENNReal.mul_pos (ENNReal.inv_pos.mpr (measure_ne_top _ _)).ne' (pos _).ne'
    have h := ENNReal.le_tsum (f:=fun l => q l * (gibbsCoordinateFiber l x).indicator
      (fun v => gibbsConditionalCoordinate μ l x {v l}) y) i
    rw [←row,indicator_of_mem mem] at h
    exact ENNReal.toReal_pos ((ENNReal.mul_pos (qp i).ne' ce.ne').trans_le h).ne' (measure_ne_top _ _)
  have irr : RealKernelIrreducible R := by
    intro x y
    let v (n : ℕ) := fun j : Fin d => if j.val < n then y j else x j
    have seq (n : ℕ) (hn : n ≤ d) : PositiveTransitionSequence R x (v n) n := by
      induction n with
      | zero => simpa [v] using PositiveTransitionSequence.nil (K := R) x
      | succ n ih =>
        apply (ih (by omega)).snoc
        apply positiveEdge _ _ ⟨n,by omega⟩
        intro j hj
        have hne : j.val ≠ n := fun e => hj (Fin.ext e)
        dsimp [v];split_ifs <;> first | rfl | omega
    apply (real_iterate_criterion_iff_positive_sequence R nn
      (realKernelPower_bounds_and_convolution_summable R nn norm).2 x y).mpr
    exact ⟨d,Nat.one_le_iff_ne_zero.mpr (NeZero.ne d),by simpa [v] using seq d le_rfl⟩
  have loop (x : Fin d → F) : 0 < R x x := positiveEdge x x 0 (fun _ _ => rfl)
  have aper x := sourceKernelPeriod_one_of_self_loop R nn norm irr (loop x) x
  refine ⟨rv.2,irr,aper,?_,?_⟩
  · intro x y h
    obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp h
    apply rv.1 x y (positiveEdge x y i ?_)
    intro j hj
    by_contra e
    exact hj (Finset.mem_singleton.mp (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm e⟩)))
  · intro S orig
    have symm (x y : Fin d → F) : R x y = 0 ↔ R y x = 0 := by
      have eq := balance x y
      constructor <;> intro e
      · rw [e,mul_zero] at eq;exact (mul_eq_zero.mp eq.symm).resolve_left (mpos y).ne'
      · rw [e,mul_zero] at eq;exact (mul_eq_zero.mp eq).resolve_left (mpos x).ne'
    exact (metropolis_original_ergodic_limits S μ mpos R nn norm symm irr (by change S.transition = realKernelENN (mhHastingsEntry m R); rw [rv.2,orig])).2.2.2.2 aper
end ProSto.Markov
