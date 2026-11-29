import ProSto.Gaussian.SourceGaussianARModel
import Mathlib.Probability.ConditionalExpectation

/-! Natural-filtration bridge for the canonical Gaussian autoregression. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Gaussian

set_option maxHeartbeats 1000000

noncomputable def sourceGaussianARPastSigma (d n : ℕ) :
    MeasurableSpace (SourceGaussianARPath d) :=
  ⨆ j ∈ Set.Iio n,
    MeasurableSpace.comap (sourceGaussianARInnovation d j) inferInstance

noncomputable def sourceGaussianARFiltration (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    MeasurableSpace (SourceGaussianARPath d) :=
  ⨆ j ∈ Set.Iic n,
    MeasurableSpace.comap (sourceGaussianARProcess d θ y₀ j) inferInstance

private theorem sourceGaussianARPastSigma_mono (d : ℕ) {n k : ℕ} (hnk : n ≤ k) :
    sourceGaussianARPastSigma d n ≤ sourceGaussianARPastSigma d k := by
  unfold sourceGaussianARPastSigma
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  apply le_iSup_of_le j
  have hj' : j < n := Set.mem_Iio.mp hj
  apply le_iSup_of_le (show j ∈ Set.Iio k by exact lt_of_lt_of_le hj' hnk)
  exact le_rfl

theorem sourceGaussianARProcess_measurable_past (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    ∀ n, Measurable[sourceGaussianARPastSigma d n]
      (sourceGaussianARProcess d θ y₀ n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have hprev : Measurable[sourceGaussianARPastSigma d (n + 1)]
          (sourceGaussianARProcess d θ y₀ n) :=
        Measurable.mono ih (sourceGaussianARPastSigma_mono d (Nat.le_succ n)) le_rfl
      have hcurrent : Measurable[sourceGaussianARPastSigma d (n + 1)]
          (sourceGaussianARInnovation d n) := by
        apply measurable_iff_comap_le.mpr
        unfold sourceGaussianARPastSigma
        exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iio.mpr (Nat.lt_succ_self n)) le_rfl
      rw [show sourceGaussianARProcess d θ y₀ (n + 1) =
          fun ω => θ • sourceGaussianARProcess d θ y₀ n ω +
            sourceGaussianARInnovation d n ω by
          funext ω
          rfl]
      exact (hprev.const_smul θ).add hcurrent

theorem sourceGaussianARHistory_le_past (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    sourceGaussianARFiltration d θ y₀ n ≤ sourceGaussianARPastSigma d n := by
  unfold sourceGaussianARFiltration
  apply iSup_le
  intro j
  apply iSup_le
  intro hj
  have hproc := sourceGaussianARProcess_measurable_past d θ y₀ j
  have hmono : sourceGaussianARPastSigma d j ≤ sourceGaussianARPastSigma d n :=
    sourceGaussianARPastSigma_mono d (Set.mem_Iic.mp hj)
  exact hproc.comap_le.trans hmono

theorem sourceGaussianAR_currentInnovation_independent_history
    (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d) (n : ℕ) :
    Indep
      (MeasurableSpace.comap (sourceGaussianARInnovation d n) inferInstance)
      (sourceGaussianARFiltration d θ y₀ n)
      (sourceGaussianARLaw d) := by
  letI : MeasurableSpace (SourceGaussianARPath d) := MeasurableSpace.pi
  let rowSigma : ℕ → MeasurableSpace (SourceGaussianARPath d) :=
    fun j => MeasurableSpace.comap (sourceGaussianARInnovation d j) inferInstance
  have hRows : iIndepFun (sourceGaussianARInnovation d) (sourceGaussianARLaw d) :=
    sourceGaussianARInnovations_iid d
  have hSigma : iIndep rowSigma (sourceGaussianARLaw d) :=
    (iIndepFun_iff_iIndep _ _ (sourceGaussianARLaw d)).mp hRows
  have hDisjoint : Disjoint ({n} : Set ℕ) (Set.Iio n) := by
    rw [Set.disjoint_left]
    intro j hj hlt
    simp only [Set.mem_singleton_iff] at hj
    subst j
    exact Nat.lt_irrefl n hlt
  have hAllLe : ∀ j, rowSigma j ≤
      (MeasurableSpace.pi : MeasurableSpace (SourceGaussianARPath d)) := by
    intro j
    exact (sourceGaussianARInnovation_measurable d j).comap_le
  have hIndep : Indep
      (⨆ j ∈ ({n} : Set ℕ), rowSigma j)
      (⨆ j ∈ Set.Iio n, rowSigma j) (sourceGaussianARLaw d) :=
    indep_iSup_of_disjoint hAllLe hSigma hDisjoint
  have hCurrent : (⨆ j ∈ ({n} : Set ℕ), rowSigma j) = rowSigma n := by simp [rowSigma]
  have hCurrentPast : Indep (rowSigma n) (sourceGaussianARPastSigma d n)
      (sourceGaussianARLaw d) := by
    change Indep (rowSigma n) (⨆ j ∈ Set.Iio n, rowSigma j)
      (sourceGaussianARLaw d)
    rw [← hCurrent]
    exact hIndep
  exact indep_of_indep_of_le hCurrentPast le_rfl
    (sourceGaussianARHistory_le_past d θ y₀ n)

theorem sourceGaussianARProcess_integrable (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    ∀ n, Integrable (sourceGaussianARProcess d θ y₀ n) (sourceGaussianARLaw d) := by
  intro n
  induction n with
  | zero => exact integrable_const y₀
  | succ n ih =>
      have heps : Integrable (sourceGaussianARInnovation d n) (sourceGaussianARLaw d) :=
        (sourceGaussianARInnovation_hasGaussianLaw d n).integrable
      change Integrable (fun ω => θ • sourceGaussianARProcess d θ y₀ n ω +
        sourceGaussianARInnovation d n ω) (sourceGaussianARLaw d)
      exact (ih.smul θ).add heps

theorem sourceGaussianAR_condExp_eq_theta_mul_state
    (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d) (n : ℕ) :
    (sourceGaussianARLaw d)[sourceGaussianARProcess d θ y₀ (n + 1) |
      sourceGaussianARFiltration d θ y₀ n] =ᵐ[sourceGaussianARLaw d]
      fun ω => θ • sourceGaussianARProcess d θ y₀ n ω := by
  let P := sourceGaussianARLaw d
  let ℱ := sourceGaussianARFiltration d θ y₀ n
  let Y := sourceGaussianARProcess d θ y₀ n
  let ε := sourceGaussianARInnovation d n
  letI : MeasurableSpace (SourceGaussianARPath d) := MeasurableSpace.pi
  letI : IsProbabilityMeasure P := sourceGaussianARLaw_isProbability d
  have hHistLe : ℱ ≤ (MeasurableSpace.pi : MeasurableSpace (SourceGaussianARPath d)) := by
    unfold ℱ sourceGaussianARFiltration
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    exact (sourceGaussianARProcess_measurable d θ y₀ j).comap_le
  have hYmeas : Measurable[ℱ] Y := by
    apply measurable_iff_comap_le.mpr
    unfold ℱ sourceGaussianARFiltration
    exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
  have hYint : Integrable Y P := by
    simpa [P, Y] using (sourceGaussianARProcess_integrable d θ y₀ n)
  have hEpsInt : Integrable ε P := by
    simpa [P, ε] using (sourceGaussianARInnovation_hasGaussianLaw d n).integrable
  have hEpsMean : (∫ ω, ε ω ∂P) = (0 : SourceGaussianARState d) := by
    calc
      (∫ ω, ε ω ∂P) = ∫ x : SourceGaussianARState d, x ∂stdGaussian _ := by
        simpa [P, ε] using
          (sourceGaussianARInnovation_law d n).integral_comp
            (f := id) (by fun_prop : AEStronglyMeasurable (id : SourceGaussianARState d →
              SourceGaussianARState d) (stdGaussian _))
      _ = 0 := integral_id_stdGaussian
  have hEpsStrong : StronglyMeasurable[MeasurableSpace.comap ε inferInstance] ε := by
    exact (comap_measurable ε).stronglyMeasurable
  have hEpsIndep := sourceGaussianAR_currentInnovation_independent_history d θ y₀ n
  have hCEeps := condExp_indep_eq
    (sourceGaussianARInnovation_measurable d n).comap_le hHistLe hEpsStrong hEpsIndep
  have hCEepsZero : P[ε | ℱ] =ᵐ[P] fun _ => (0 : SourceGaussianARState d) := by
    filter_upwards [hCEeps] with ω hω
    rw [hω]
    change (∫ x, ε x ∂P) = 0
    exact hEpsMean
  have hCEY : P[Y | ℱ] =ᵐ[P] Y :=
    Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable hHistLe hYmeas.stronglyMeasurable hYint)
  have hScale := condExp_smul (μ := P) θ Y ℱ
  have hAdd := condExp_add (hYint.smul θ) hEpsInt ℱ
  have hrec : sourceGaussianARProcess d θ y₀ (n + 1) =
      fun ω => θ • Y ω + ε ω := by
    funext ω
    rfl
  have hCEsum : P[θ • Y + ε | ℱ] =ᵐ[P] fun ω => θ • Y ω := by
    filter_upwards [hAdd, hScale, hCEY, hCEepsZero] with ω hAddω hScaleω hYω hEpsω
    rw [hAddω, Pi.add_apply, hScaleω, Pi.smul_apply, hYω, hEpsω]
    simp
  rw [hrec]
  exact hCEsum

end ProSto.Gaussian
