import ProSto.Poisson.PpsWeakMarkovResidualKernelMixing
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Finite-history conditioning at a random prefix

Source: `ch-poisson.tex:549–571`. Split a finite iid exponential block into
the first `m` waits and the next finite future vector. The event `N_s=m` is
`T_m≤s` together with survival of the next wait beyond `s-T_m`. This module
proves a rectangle factorization under that event: every measurable event of
the random prefix factors from every finite residual-arrival event.

This derives the finite interarrival-history step from the product law and
the source's fixed-prefix memorylessness calculation, without assuming the
Markov property. It does not identify an arbitrary PPS path law with this
finite interarrival model or pass to the full natural filtration/future path.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- The finite interarrival-history event corresponding to `N_s=m`. -/
def ppsRandomPrefixCountEvent {m n : ℕ} (s : ℝ)
    (z : (Fin m → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  ppsFixedPrefixTime z.1 ≤ s ∧
    z.2 0 ∈ Ioi (s - ppsFixedPrefixTime z.1)

/-- The first residual future arrival has occurred by duration `t`. -/
def ppsRandomPrefixFutureArrivalEvent {m n : ℕ} (s t : ℝ)
    (z : (Fin m → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  ppsFiniteWaitSum
    (ppsShiftResidualVector (n := n) (s - ppsFixedPrefixTime z.1) z.2) ≤ t

private theorem expProduct_survival_shift_finiteSum
    (rate r t : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | v 0 ∈ Ioi r ∧
        ppsFiniteWaitSum (ppsShiftResidualVector (n := n) r v) ≤ t} =
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | v 0 ∈ Ioi r} *
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | ppsFiniteWaitSum v ≤ t} := by
  let μ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let S : Set (Fin (n + 1) → ℝ) := {v | v 0 ∈ Ioi r}
  let D : Set (Fin (n + 1) → ℝ) := {v | ppsFiniteWaitSum v ≤ t}
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have hD : MeasurableSet D := by
    apply measurableSet_le
    · unfold ppsFiniteWaitSum
      fun_prop
    · exact measurable_const
  have hshift : Measurable (ppsShiftResidualVector (n := n) r) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp [ppsShiftResidualVector]
      fun_prop
    · simp [ppsShiftResidualVector, hi]
      fun_prop
  have hpre : MeasurableSet
      (ppsShiftResidualVector (n := n) r ⁻¹' D) := hD.preimage hshift
  have htail : μ S ≠ 0 := by
    have hrect : S = Set.univ.pi (fun i : Fin (n + 1) =>
        if i = 0 then Ioi r else Set.univ) := by
      ext v
      simp [S]
    rw [hrect, Measure.pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i : Fin (n + 1) => ProbabilityTheory.expMeasure rate
        (if i = 0 then Ioi r else Set.univ)) (Finset.mem_univ 0)]
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)),
        ProbabilityTheory.expMeasure rate (if i = 0 then Ioi r else Set.univ) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hi0 : i ≠ 0 := Finset.ne_of_mem_erase hi
      simp [hi0]
    rw [hrest]
    simp
    rw [ProSto.Poisson.ExponentialMeasureMemoryless.expMeasure_tail_formula
      rate hrate r hr]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hlaw : ProbabilityTheory.cond μ S
      (ppsShiftResidualVector (n := n) r ⁻¹' D) = μ D := by
    simpa [μ, S, D] using
      pps_conditional_shifted_finite_arrival_sum_event rate r t hrate hr n
  have hmul := congrArg (fun q : ℝ≥0∞ => μ S * q) hlaw
  rw [ProbabilityTheory.cond_apply' hpre μ] at hmul
  have htailTop : μ S ≠ ∞ := measure_ne_top μ S
  have hfactor : μ (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D)) =
      μ S * μ D := by
    calc
      μ (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D)) =
          μ S * ((μ S)⁻¹ * μ (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel htail htailTop, one_mul]
      _ = μ S * μ D := hmul
  simpa [μ, S, D, Set.inter_def, and_left_comm, and_comm, and_assoc] using hfactor

/-- Under the iid finite interarrival product law, conditioning on exactly
`m` arrivals by `s` leaves every finite residual-arrival event independent of
any measurable event in the first `m` waits. -/
theorem pps_randomPrefix_event_factorization
    (rate s t : ℝ) {m n : ℕ} (hrate : 0 < rate)
    (A : Set (Fin m → ℝ)) (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).prod
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z ∧
        ppsRandomPrefixFutureArrivalEvent s t z} =
    (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).prod
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z} *
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | ppsFiniteWaitSum v ≤ t} := by
  let μpre : Measure (Fin m → ℝ) :=
    Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)
  let μfuture : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let S₁ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z ∧
      ppsRandomPrefixFutureArrivalEvent s t z}
  let S₀ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z}
  let D : Set (Fin (n + 1) → ℝ) := {v | ppsFiniteWaitSum v ≤ t}
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure μpre := by
    dsimp [μpre]
    infer_instance
  letI : IsProbabilityMeasure μfuture := by
    dsimp [μfuture]
    infer_instance
  have hTime : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) => ppsFixedPrefixTime z.1) := by
    unfold ppsFixedPrefixTime
    fun_prop
  have hFirst : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) => z.2 0) := by
    fun_prop
  have hCount : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) | ppsRandomPrefixCountEvent s z} := by
    unfold ppsRandomPrefixCountEvent
    change MeasurableSet {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
      ppsFixedPrefixTime z.1 ≤ s ∧
      s - ppsFixedPrefixTime z.1 < z.2 0}
    exact (measurableSet_le hTime measurable_const).inter
      (measurableSet_lt (measurable_const.sub hTime) hFirst)
  have hShift : Measurable
      (fun z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) =>
        ppsShiftResidualVector (n := n) (s - ppsFixedPrefixTime z.1) z.2) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp [ppsShiftResidualVector]
      fun_prop
    · simp [ppsShiftResidualVector, hi]
      fun_prop
  have hSum : Measurable (ppsFiniteWaitSum (n := n)) := by
    unfold ppsFiniteWaitSum
    fun_prop
  have hFuture : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
        ppsRandomPrefixFutureArrivalEvent s t z} := by
    unfold ppsRandomPrefixFutureArrivalEvent
    exact measurableSet_le (hSum.comp hShift) measurable_const
  have hApre : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) | z.1 ∈ A} :=
    hA.preimage measurable_fst
  have hS₀ : MeasurableSet S₀ := by
    dsimp [S₀]
    exact hApre.inter hCount
  have hS₁ : MeasurableSet S₁ := by
    dsimp [S₁]
    exact hApre.inter (hCount.inter hFuture)
  have hD : MeasurableSet D := by
    dsimp [D]
    exact measurableSet_le hSum measurable_const
  have hsection (pre : Fin m → ℝ) :
      μfuture (Prod.mk pre ⁻¹' S₁) =
        μfuture (Prod.mk pre ⁻¹' S₀) * μfuture D := by
    by_cases hApre' : pre ∈ A
    · by_cases hTm : ppsFixedPrefixTime pre ≤ s
      · have hfix := expProduct_survival_shift_finiteSum rate
          (s - ppsFixedPrefixTime pre) t hrate
          (sub_nonneg.mpr hTm) n
        simpa [S₁, S₀, D, ppsRandomPrefixCountEvent,
          ppsRandomPrefixFutureArrivalEvent, hApre', hTm,
          Set.mem_Ioi, and_left_comm, and_comm, and_assoc] using hfix
      · simp [S₁, S₀, D, ppsRandomPrefixCountEvent,
          ppsRandomPrefixFutureArrivalEvent, hApre', hTm]
    · simp [S₁, S₀, D, ppsRandomPrefixCountEvent,
        ppsRandomPrefixFutureArrivalEvent, hApre']
  rw [Measure.prod_apply hS₁, Measure.prod_apply hS₀]
  calc
    (∫⁻ pre, μfuture (Prod.mk pre ⁻¹' S₁) ∂μpre) =
        ∫⁻ pre, μfuture (Prod.mk pre ⁻¹' S₀) * μfuture D ∂μpre := by
          apply lintegral_congr
          intro pre
          exact hsection pre
    _ = (∫⁻ pre, μfuture (Prod.mk pre ⁻¹' S₀) ∂μpre) * μfuture D := by
          rw [lintegral_mul_const (μfuture D)
            (measurable_measure_prodMk_left hS₀)]

end ProSto.Poisson
