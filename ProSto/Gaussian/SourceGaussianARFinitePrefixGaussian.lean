import ProSto.Gaussian.SourceGaussianARConditionalMean
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Precise interpretation of the source's “Gaussian in a sense to specify”:
every finite prefix `(Y₀,…,Yₙ)`, viewed as a random vector in the finite
product of the state space, has a Gaussian law. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Gaussian

set_option maxHeartbeats 1000000

noncomputable def sourceGaussianARPrefix (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d)
    (n : ℕ) (ω : SourceGaussianARPath d) : Fin (n + 1) → SourceGaussianARState d :=
  fun i => sourceGaussianARProcess d θ y₀ i.val ω

private theorem sourceGaussianARPrefix_measurable (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    Measurable (sourceGaussianARPrefix d θ y₀ n) := by
  apply measurable_pi_iff.mpr
  intro i
  exact sourceGaussianARProcess_measurable d θ y₀ i.val

private theorem sourceGaussianARPrefix_measurable_history (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    Measurable[sourceGaussianARFiltration d θ y₀ n]
      (sourceGaussianARPrefix d θ y₀ n) := by
  letI : MeasurableSpace (SourceGaussianARPath d) :=
    sourceGaussianARFiltration d θ y₀ n
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_iff_comap_le.mpr
  unfold sourceGaussianARFiltration
  exact le_iSup_of_le i.val <| le_iSup_of_le
    (Set.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)) le_rfl

private theorem sourceGaussianARPrefix_hasGaussianLaw (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    ∀ n, HasGaussianLaw (sourceGaussianARPrefix d θ y₀ n)
      (sourceGaussianARLaw d) := by
  intro n
  induction n with
  | zero =>
      let c : Fin 1 → SourceGaussianARState d := fun _ => y₀
      have hcMeas : AEMeasurable (fun _ : SourceGaussianARPath d => c)
          (sourceGaussianARLaw d) := measurable_const.aemeasurable
      have hcMap : (sourceGaussianARLaw d).map (fun _ => c) = Measure.dirac c := by
        rw [Measure.map_const]
        simp
      have hconst : HasGaussianLaw (fun _ : SourceGaussianARPath d => c)
          (sourceGaussianARLaw d) := by
        refine ⟨hcMeas, ?_⟩
        rw [hcMap]
        exact instIsGaussianDirac
      have hEq : (fun _ : SourceGaussianARPath d => c) =
          sourceGaussianARPrefix d θ y₀ 0 := by
        funext ω i
        fin_cases i
        rfl
      exact hconst.congr (Filter.EventuallyEq.of_eq hEq)
  | succ n ih =>
      let H := sourceGaussianARPrefix d θ y₀ n
      let ε := sourceGaussianARInnovation d n
      let P := sourceGaussianARLaw d
      let ℱ := sourceGaussianARFiltration d θ y₀ n
      let T : (Fin (n + 1) → SourceGaussianARState d) × SourceGaussianARState d →L[ℝ]
          (Fin (n + 2) → SourceGaussianARState d) := by
        refine
          { toFun := fun p => Fin.snoc p.1
              (θ • p.1 (Fin.last n) + p.2)
            map_add' := ?_
            map_smul' := ?_
            cont := ?_ }
        · intro x y
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [smul_add, add_assoc, add_left_comm, add_comm]
          · simp
        · intro c x
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc, smul_smul, mul_comm]
          · simp
        · fun_prop
      have hIndepHist : Indep
          (MeasurableSpace.comap H inferInstance)
          (MeasurableSpace.comap ε inferInstance) P := by
        have hCurrent := sourceGaussianAR_currentInnovation_independent_history d θ y₀ n
        have hSub := (sourceGaussianARPrefix_measurable_history d θ y₀ n).comap_le
        have hInd := indep_of_indep_of_le hCurrent.symm hSub le_rfl
        exact hInd
      have hIndepFun : H ⟂ᵢ[P] ε :=
        (IndepFun_iff_Indep H ε P).mpr hIndepHist
      have hPair : HasGaussianLaw (fun ω => (H ω, ε ω)) P :=
        IndepFun.hasGaussianLaw ih (sourceGaussianARInnovation_hasGaussianLaw d n)
          hIndepFun
      have hT : HasGaussianLaw (fun ω => T (H ω, ε ω)) P := by
        exact hPair.map T.toContinuousLinearMap
      have hEq : (fun ω => T (H ω, ε ω)) = sourceGaussianARPrefix d θ y₀ (n + 1) := by
        funext ω i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [T, H, ε, sourceGaussianARPrefix,
            sourceGaussianARProcess_recurrence]
        · simp [T, H, sourceGaussianARPrefix]
      exact hT.congr (Filter.EventuallyEq.of_eq hEq)

/-- Finite-dimensional Gaussianity of the source autoregressive process. -/
theorem sourceGaussianAR_finite_prefix_hasGaussianLaw
    (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d) (n : ℕ) :
    HasGaussianLaw (sourceGaussianARPrefix d θ y₀ n) (sourceGaussianARLaw d) :=
  sourceGaussianARPrefix_hasGaussianLaw d θ y₀ n

end ProSto.Gaussian
