import ProSto.Brownian.ItoSourceDeterministicTimeDomain
import ProSto.Brownian.ItoSourceCompletedElementaryAgreement
import ProSto.Brownian.ItoSourceElementaryWiener

/-! Actual deterministic dyadic steps in the source Wiener Hilbert space.
Both endpoint conventions and the positive-time restriction are derived;
the Wiener image is the actual finite source stochastic sum. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

def sourceItoDeterministicDyadicStep (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) (fun i (_ : Unit) => c i) (2^m) (t : ℝ) ()

lemma sourceItoDeterministicDyadicStep_cadlag (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) :
    IsCadlag (sourceItoDeterministicDyadicStep T m c) :=
  itoSourceElementaryCadlagIntegrand_cadlag _ (itoSourceDyadicGrid_monotone T m) _ _ ()

def sourceItoDeterministicDyadicWiener (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) : SourceWienerHilbert :=
  ∑ i ∈ Finset.range (2^m), c i • sourceWienerInterval (itoSourceDyadicGrid T m i) (itoSourceDyadicGrid T m (i+1))

lemma sourceItoWienerTime_ae_ne (τ : ℕ → ℝ≥0) :
    ∀ᵐ r ∂sourceWienerTimeMeasure, ∀ i : ℕ, r≠(τ i : ℝ) := by
  letI : NullSingletonClass sourceWienerTimeMeasure := by
    unfold sourceWienerTimeMeasure
    infer_instance
  exact ae_all_iff.mpr (fun i => sourceWienerTimeMeasure.ae_ne (τ i : ℝ))

lemma sourceItoDeterministicDyadicWiener_ae (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) :
    (sourceItoDeterministicDyadicWiener T m c : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure]
      (fun r => ∑ i ∈ Finset.range (2^m),
        if r∈Ioc (itoSourceDyadicGrid T m i : ℝ) (itoSourceDyadicGrid T m (i+1) : ℝ) then c i else 0) := by
  classical
  have hterm (i : ℕ) : ((c i • sourceWienerInterval (itoSourceDyadicGrid T m i)
      (itoSourceDyadicGrid T m (i+1)) : SourceWienerHilbert) : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure]
      (fun r => if r∈Ioc (itoSourceDyadicGrid T m i : ℝ) (itoSourceDyadicGrid T m (i+1) : ℝ) then c i else 0) := by
    have hi := indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
      (hμs := sourceWienerTimeMeasure_Ioc_finite (itoSourceDyadicGrid T m i) (itoSourceDyadicGrid T m (i+1))) (c := (1 : ℝ))
    filter_upwards [Lp.coeFn_smul (c i) (sourceWienerInterval (itoSourceDyadicGrid T m i)
      (itoSourceDyadicGrid T m (i+1))),hi] with r hs hi
    change sourceWienerInterval (itoSourceDyadicGrid T m i) (itoSourceDyadicGrid T m (i+1)) r=_ at hi
    rw [hs]
    change c i * (sourceWienerInterval (itoSourceDyadicGrid T m i) (itoSourceDyadicGrid T m (i+1)) r)=_
    rw [hi]
    by_cases hr : r∈Ioc (itoSourceDyadicGrid T m i : ℝ) (itoSourceDyadicGrid T m (i+1) : ℝ)
    · simp [hr,smul_eq_mul]
    · simp [hr]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (2^m))
    (fun i => c i • sourceWienerInterval (itoSourceDyadicGrid T m i) (itoSourceDyadicGrid T m (i+1))),
      ae_all_iff.mpr hterm] with r hsum hr
  unfold sourceItoDeterministicDyadicWiener
  rw [hsum]
  exact Finset.sum_congr rfl (fun i hi => hr i)

/-- The actual càdlàg deterministic step vector is the same Wiener L2
class as the printed finite interval combination, including zero horizon. -/
theorem sourceItoDeterministicDyadicStep_timeVector (T : ℝ≥0) (m : ℕ) (c : ℕ → ℝ) :
    sourceItoDeterministicTimeVector (sourceItoDeterministicDyadicStep T m c)
      (sourceItoDeterministicDyadicStep_cadlag T m c) T=sourceItoDeterministicDyadicWiener T m c := by
  classical
  apply Lp.ext
  filter_upwards [sourceItoDeterministicTimeVector_ae (sourceItoDeterministicDyadicStep T m c)
    (sourceItoDeterministicDyadicStep_cadlag T m c) T,
    sourceItoDeterministicDyadicWiener_ae T m c,sourceItoWienerTime_ae_ne (itoSourceDyadicGrid T m),
    (ae_restrict_mem measurableSet_Ici : ∀ᵐ r ∂sourceWienerTimeMeasure, r∈Ici (0 : ℝ))] with r hleft hright hne hnonneg
  rw [hleft,hright]
  have hz : r≠0 := by simpa only [itoSourceDyadicGrid_zero,NNReal.coe_zero] using hne 0
  have hraw : sourceItoDeterministicTimeFunction (sourceItoDeterministicDyadicStep T m c) T r=
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) (fun i (_ : Unit) => c i) (2^m) r () := by
    unfold sourceItoDeterministicTimeFunction
    by_cases hr : r∈Ioc (0 : ℝ) T
    · rw [indicator_of_mem hr]
      unfold sourceItoDeterministicDyadicStep
      rw [Real.coe_toNNReal r hnonneg]
    · rw [indicator_of_notMem hr]
      symm
      apply itoSourceDyadicIntegrand_zero_outside
      intro hI
      exact hr ⟨lt_of_le_of_ne hI.1 hz.symm,hI.2.le⟩
  rw [hraw]
  unfold itoSourceElementaryCadlagIntegrand
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : r∈Ico (itoSourceDyadicGrid T m i : ℝ) (itoSourceDyadicGrid T m (i+1) : ℝ) ↔
      r∈Ioc (itoSourceDyadicGrid T m i : ℝ) (itoSourceDyadicGrid T m (i+1) : ℝ) := by
    constructor
    · exact fun h => ⟨lt_of_le_of_ne h.1 (hne i).symm,h.2.le⟩
    · exact fun h => ⟨h.1.le,lt_of_le_of_ne h.2 (hne (i+1))⟩
  simp only [hmem]

end
end ProSto.Brownian
