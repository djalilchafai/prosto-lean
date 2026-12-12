import ProSto.Martingales.DoobStoppedProcess
import ProSto.Martingales.DoobBoundedStoppingExpectation
import Mathlib.Probability.Martingale.OptionalSampling

/-!
# Random-time martingale identity: bounded case

Source: `ch-martingales.tex:1289–1308`. For `A ∈ ℱ_S`, the proof partitions
`A` into `A ∩ {S=n}`. On each part, the stopped martingale's set-integral
identity replaces `M_T` by `M_{n∧T}`; summing the parts gives the conditional
expectation characterization. This module treats only the bounded case and
does not invoke Mathlib's optional-sampling theorem.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The source's finite partition of an event in the stopping-time σ-field.
This purely integral identity expands an event by `S=n`, using the almost
sure bound `S≤N`. -/
theorem setIntegral_eq_sum_stoppingPartition
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (S : Ω → ℕ) (hS : ∀ n, MeasurableSet {ω | S ω ≤ n})
    (N : ℕ) (hBound : ∀ᵐ ω ∂μ, S ω ≤ N)
    (A : Set Ω) (hA : MeasurableSet A)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∫ ω in A, f ω ∂μ =
      ∑ n ∈ Finset.range (N + 1),
        ∫ ω in A ∩ {ω | S ω = n}, f ω ∂μ := by
  let part : ℕ → Ω → ℝ := fun n =>
    (A ∩ {ω | S ω = n}).indicator f
  have hEventMeas (n : ℕ) : MeasurableSet (A ∩ {ω | S ω = n}) := by
    by_cases hn : n = 0
    · subst n
      have hEq : {ω | S ω = 0} = {ω | S ω ≤ 0} := by
        ext ω
        simp
      rw [hEq]
      exact hA.inter (hS 0)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hEq : {ω | S ω = k + 1} = {ω | S ω ≤ k + 1} \ {ω | S ω ≤ k} := by
        ext ω
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
        omega
      rw [hEq]
      exact hA.inter ((hS (k + 1)).diff (hS k))
  have hdecomp : (A.indicator f) =ᵐ[μ]
      fun ω => ∑ n ∈ Finset.range (N + 1), part n ω := by
    filter_upwards [hBound] with ω hω
    by_cases hAω : ω ∈ A
    · have hmem : S ω ∈ Finset.range (N + 1) := by
        simp only [Finset.mem_range]
        omega
      have hsum : (∑ n ∈ Finset.range (N + 1), part n ω) = f ω := by
        rw [Finset.sum_eq_single_of_mem (S ω) hmem]
        · simp [part, hAω]
        · intro n hn hneq
          have hne : S ω ≠ n := Ne.symm hneq
          simp [part, hAω, hne]
      simp [hAω, hsum]
    · simp [hAω, part]
  have hpartInt : ∀ n ∈ Finset.range (N + 1), Integrable (part n) μ := by
    intro n hn
    exact hf.indicator (hEventMeas n)
  calc
    ∫ ω in A, f ω ∂μ = ∫ ω, A.indicator f ω ∂μ := (integral_indicator hA).symm
    _ = ∫ ω, ∑ n ∈ Finset.range (N + 1), part n ω ∂μ := integral_congr_ae hdecomp
    _ = ∑ n ∈ Finset.range (N + 1), ∫ ω, part n ω ∂μ :=
      integral_finsetSum _ hpartInt
    _ = ∑ n ∈ Finset.range (N + 1),
        ∫ ω in A ∩ {ω | S ω = n}, f ω ∂μ := by
      apply Finset.sum_congr rfl
      intro n hn
      exact integral_indicator (hEventMeas n)

/-- In the first source case, when `T` is bounded and `S ≤ T`, the terminal
value is the conditional expectation at `S`. The finite partition argument
is expressed through the set-integral characterization of conditional
expectation; the partition identity itself is stated as a source interface
for the next assembly step. -/
theorem randomStopping_condExp_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (S T : Ω → ℕ)
    (hS : ∀ n, MeasurableSet[ℱ n] {ω | S ω ≤ n})
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (hST : ∀ᵐ ω ∂μ, S ω ≤ T ω)
    (N : ℕ) (hTBound : ∀ᵐ ω ∂μ, T ω ≤ N) :
    μ[fun ω => M (T ω) ω |
      (show IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) from by
        intro n
        simpa using hS n).measurableSpace] =ᵐ[μ]
      fun ω => M (S ω) ω := by
  let hSstop : IsStoppingTime ℱ (fun ω => (S ω : WithTop ℕ)) := by
    intro n
    simpa using hS n
  let hTstop : IsStoppingTime ℱ (fun ω => (T ω : WithTop ℕ)) := by
    intro n
    simpa using hT n
  let σS := hSstop.measurableSpace
  let Y : ℕ → Ω → ℝ := fun n ω => stoppedAt M T n ω
  have hY : Martingale Y ℱ μ :=
    stopped_martingale_of_stoppingTime μ ℱ M hM T hT
  have hTInt : Integrable (fun ω => M (T ω) ω) μ :=
    (bounded_stopping_integral_eq μ ℱ M hM T hT N hTBound).1
  have hSBound : ∀ᵐ ω ∂μ, S ω ≤ N := by
    filter_upwards [hST, hTBound] with ω hSTω hTω
    exact hSTω.trans hTω
  have hSInt : Integrable (fun ω => M (S ω) ω) μ :=
    (bounded_stopping_integral_eq μ ℱ M hM S hS N hSBound).1
  have hSprogressive : IsStronglyProgressive ℱ M :=
    hM.stronglyAdapted.isStronglyProgressive_of_discrete
  have hSmeas : Measurable[σS] (fun ω => M (S ω) ω) := by
    change Measurable[σS] (stoppedValue M (fun ω => (S ω : WithTop ℕ)))
    exact measurable_stoppedValue hSprogressive hSstop
  have hSetIntegral : ∀ A : Set Ω, MeasurableSet[σS] A →
      ∫ ω in A, M (S ω) ω ∂μ = ∫ ω in A, M (T ω) ω ∂μ := by
    intro A hA
    have hAmeas : MeasurableSet[mΩ] A := hSstop.measurableSpace_le A hA
    have hSTbound : ∀ᵐ ω ∂μ, S ω ≤ N := by
      filter_upwards [hST, hTBound] with ω hSTω hTω
      exact hSTω.trans hTω
    have hTpartition := setIntegral_eq_sum_stoppingPartition
      S (fun n => (ℱ.le n) _ (hS n)) N hSTbound A hAmeas
      (fun ω => M (T ω) ω) hTInt
    have hSpartition := setIntegral_eq_sum_stoppingPartition
      S (fun n => (ℱ.le n) _ (hS n)) N hSTbound A hAmeas
      (fun ω => M (S ω) ω) hSInt
    have hPart (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
        ∫ ω in A ∩ {ω | S ω = n}, M (T ω) ω ∂μ =
          ∫ ω in A ∩ {ω | S ω = n}, M (S ω) ω ∂μ := by
      have hnle : n ≤ N := by simp only [Finset.mem_range] at hn; omega
      have hAn : MeasurableSet[ℱ n] (A ∩ {ω | S ω = n}) := by
        simpa using (hSstop.measurableSet_inter_eq_iff A n).mp
          (hA.inter (hSstop.measurableSet_eq' n))
      have hterminal : Y N =ᵐ[μ] fun ω => M (T ω) ω := by
        filter_upwards [hTBound] with ω hω
        simp [Y, stoppedAt, Nat.min_eq_right hω]
      have hset := hY.setIntegral_eq hnle
        (s := A ∩ {ω | S ω = n}) hAn
      calc
        ∫ ω in A ∩ {ω | S ω = n}, M (T ω) ω ∂μ =
            ∫ ω in A ∩ {ω | S ω = n}, Y N ω ∂μ := by
          exact setIntegral_congr_ae ((ℱ.le n) _ hAn)
            (hterminal.symm.mono fun ω hω hmem => hω)
        _ = ∫ ω in A ∩ {ω | S ω = n}, Y n ω ∂μ := hset.symm
        _ = ∫ ω in A ∩ {ω | S ω = n}, M (S ω) ω ∂μ := by
          apply setIntegral_congr_ae ((ℱ.le n) _ hAn)
          filter_upwards [hST] with ω hSTω hmem
          have hnS : S ω = n := by simpa using hmem.2
          have hNleT : n ≤ T ω := hnS ▸ hSTω
          simp [Y, stoppedAt, hnS, Nat.min_eq_left hNleT]
    calc
      ∫ ω in A, M (S ω) ω ∂μ =
          ∑ n ∈ Finset.range (N + 1),
            ∫ ω in A ∩ {ω | S ω = n}, M (S ω) ω ∂μ := hSpartition
      _ = ∑ n ∈ Finset.range (N + 1),
            ∫ ω in A ∩ {ω | S ω = n}, M (T ω) ω ∂μ := by
        apply Finset.sum_congr rfl
        intro n hn
        exact (hPart n hn).symm
      _ = ∫ ω in A, M (T ω) ω ∂μ := hTpartition.symm
  have hCE := ae_eq_condExp_of_forall_setIntegral_eq hSstop.measurableSpace_le
    hTInt (fun A hA hAfin => hSInt.integrableOn)
    (fun A hA hAfin => hSetIntegral A hA)
    hSmeas.aestronglyMeasurable
  exact hCE.symm

end ProSto.Martingales
