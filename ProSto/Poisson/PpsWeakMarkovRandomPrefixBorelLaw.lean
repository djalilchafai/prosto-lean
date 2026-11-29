import ProSto.Poisson.PpsWeakMarkovRandomPrefixFiniteHistory

/-!
# Finite residual-vector law under a random prefix

Source: `ch-poisson.tex`, proof of `pps-markov-faible`, lines 554–571. For a
fixed prefix, the shifted finite residual vector has the iid exponential law
as a measure, hence on every measurable set. Integrating that identity over
the prefix under `{N_s=m}` gives a rectangle factorization for every
measurable future-vector event, extending the arrival-threshold event proved
in `PpsWeakMarkovRandomPrefixFiniteHistory`.

This is still a finite product interarrival model. Identifying its law with a
general PPS path law, and passing to the natural filtration or the full future
process, are separate gaps.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

private theorem expProduct_survival_shift_borel
    (rate r : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) {n : ℕ}
    (D : Set (Fin (n + 1) → ℝ)) (hD : MeasurableSet D) :
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | v 0 ∈ Ioi r ∧
        ppsShiftResidualVector (n := n) r v ∈ D} =
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {v | v 0 ∈ Ioi r} *
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) D := by
  let μ : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let S : Set (Fin (n + 1) → ℝ) := {v | v 0 ∈ Ioi r}
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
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
    rw [ExponentialMeasureMemoryless.expMeasure_tail_formula rate hrate r hr]
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hlaw : ProbabilityTheory.cond μ S
      (ppsShiftResidualVector (n := n) r ⁻¹' D) = μ D := by
    have hmap := cond_expProduct_shifted_finite_residual_law rate r hrate hr n
    have heval := congrArg (fun q : Measure (Fin (n + 1) → ℝ) => q D) hmap
    rw [Measure.map_apply hshift hD] at heval
    simpa [μ, S] using heval
  have hmul := congrArg (fun q : ℝ≥0∞ => μ S * q) hlaw
  rw [ProbabilityTheory.cond_apply' hpre μ] at hmul
  have htailTop : μ S ≠ ∞ := measure_ne_top μ S
  have hfactor : μ (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D)) =
      μ S * μ D := by
    calc
      μ (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D)) =
          μ S * ((μ S)⁻¹ * μ
            (S ∩ (ppsShiftResidualVector (n := n) r ⁻¹' D))) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel htail htailTop, one_mul]
      _ = μ S * μ D := hmul
  simpa [μ, S, Set.inter_def, and_left_comm, and_comm, and_assoc] using hfactor

/-- Under the finite iid exponential product law, conditioning on exactly
`m` arrivals by `s` makes the entire finite residual-wait vector independent
of every measurable event of the first `m` waits, with its original iid law. -/
theorem pps_randomPrefix_borel_factorization
    (rate s : ℝ) {m n : ℕ} (hrate : 0 < rate)
    (A : Set (Fin m → ℝ)) (hA : MeasurableSet A)
    (D : Set (Fin (n + 1) → ℝ)) (hD : MeasurableSet D) :
    (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).prod
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z ∧
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime z.1) z.2 ∈ D} =
    (Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)).prod
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z} *
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) D := by
  let μpre : Measure (Fin m → ℝ) :=
    Measure.pi (fun _ : Fin m => ProbabilityTheory.expMeasure rate)
  let μfuture : Measure (Fin (n + 1) → ℝ) :=
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  let S₁ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z ∧
      ppsShiftResidualVector (n := n)
        (s - ppsFixedPrefixTime z.1) z.2 ∈ D}
  let S₀ : Set ((Fin m → ℝ) × (Fin (n + 1) → ℝ)) :=
    {z | z.1 ∈ A ∧ ppsRandomPrefixCountEvent s z}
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
      ppsFixedPrefixTime z.1 ≤ s ∧ s - ppsFixedPrefixTime z.1 < z.2 0}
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
  have hFuture : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) |
        ppsShiftResidualVector (n := n)
          (s - ppsFixedPrefixTime z.1) z.2 ∈ D} := hD.preimage hShift
  have hApre : MeasurableSet
      {z : (Fin m → ℝ) × (Fin (n + 1) → ℝ) | z.1 ∈ A} :=
    hA.preimage measurable_fst
  have hS₀ : MeasurableSet S₀ := by
    dsimp [S₀]
    exact hApre.inter hCount
  have hS₁ : MeasurableSet S₁ := by
    dsimp [S₁]
    exact hApre.inter (hCount.inter hFuture)
  have hsection (pre : Fin m → ℝ) :
      μfuture (Prod.mk pre ⁻¹' S₁) =
        μfuture (Prod.mk pre ⁻¹' S₀) * μfuture D := by
    by_cases hApre' : pre ∈ A
    · by_cases hTm : ppsFixedPrefixTime pre ≤ s
      · have hfix := expProduct_survival_shift_borel rate
          (s - ppsFixedPrefixTime pre) hrate (sub_nonneg.mpr hTm) D hD
        simpa [S₁, S₀, ppsRandomPrefixCountEvent,
          hApre', hTm, Set.mem_Ioi, and_left_comm, and_comm, and_assoc] using hfix
      · simp [S₁, S₀, ppsRandomPrefixCountEvent, hApre', hTm]
    · simp [S₁, S₀, ppsRandomPrefixCountEvent, hApre']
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
