import ProSto.Brownian.BmpropBlumenthalMonotoneClass

/-!
# Blumenthal zero-one law without a pathwise choice at time zero

Source: `ch-brownien.tex`, proof of `bmprop` (i), lines 644–645. The course
states that `B₀=0` when adjoining time zero to the positive-time process. For
the general probability-space interface `IsBrownianReal`, the available fact
is only `B₀=0` almost surely. This file replaces the time-zero coordinate in
each event by zero, proves that the replacement is measurable with respect to
the positive-time process, and transfers probabilities using AE equality.
No completeness of the ambient measurable space is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace ProSto.Brownian

/-- An event in the natural `F₀₊` is, up to a null set, an event of the
positive-time process. The representative is obtained by replacing the
time-zero coordinate in a measurable past-path event by zero. -/
theorem bmprop_F0plus_event_ae_positive_process
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (A : Set Ω)
    (hA : MeasurableSet[bmpropF0plus (MeasureTheory.Filtration.natural B
      (fun t => (hadapt t).stronglyMeasurable))] A) :
    ∃ Apos, MeasurableSet[MeasurableSpace.pi.comap
      (fun ω (t : {t : ℝ≥0 // 0 < t}) => B t.1 ω)] Apos ∧ A =ᵐ[P] Apos := by
  let hStrong : ∀ t, StronglyMeasurable (B t) := fun t =>
    (hadapt t).stronglyMeasurable
  let F : MeasureTheory.Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
    MeasureTheory.Filtration.natural B hStrong
  let past : Ω → Set.Iic (1 : ℝ≥0) → ℝ := brownianPastPath (B := B) 1
  let pastZero : Ω → Set.Iic (1 : ℝ≥0) → ℝ := fun ω t =>
    if ht : (t : ℝ≥0) = 0 then 0 else B t ω

  have hAall : MeasurableSet[bmpropF0plusAll F] A := by
    rw [← bmpropF0plus_eq_all F]
    exact hA
  have hAt : MeasurableSet[F 1] A :=
    (MeasurableSpace.measurableSet_iInf.mp hAall) ⟨1, by norm_num⟩
  have hAtNatural : MeasurableSet[
      MeasureTheory.Filtration.natural B hStrong 1] A := by
    simpa [F] using hAt
  rw [MeasureTheory.Filtration.natural_eq_comap B hStrong 1] at hAtNatural
  obtain ⟨D, hD, hAeq⟩ := MeasurableSpace.measurableSet_comap.mp hAtNatural

  have hPastZeroLe : MeasurableSpace.comap pastZero inferInstance ≤
      MeasurableSpace.pi.comap
        (fun ω (t : {t : ℝ≥0 // 0 < t}) => B t.1 ω) := by
    rw [MeasurableSpace.comap_process_pi, MeasurableSpace.comap_process_pi]
    apply iSup_le
    intro t
    by_cases ht : (t : ℝ≥0) = 0
    · have hteq : t = ⟨(0 : ℝ≥0), by norm_num⟩ := Subtype.ext ht
      subst t
      have hconst : (fun ω => if h : (0 : ℝ≥0) = 0 then 0 else B 0 ω) =
          fun _ : Ω => (0 : ℝ) := by
        funext ω
        simp
      rw [hconst, MeasurableSpace.comap_const]
      exact bot_le
    · have htpos : 0 < (t : ℝ≥0) := lt_of_le_of_ne
        (show (0 : ℝ≥0) ≤ (t : ℝ≥0) by positivity) (Ne.symm ht)
      apply le_iSup_of_le ⟨t, htpos⟩
      have hfun : (fun ω => if h : (t : ℝ≥0) = 0 then 0 else B t ω) =
          fun ω => B (⟨(t : ℝ≥0), htpos⟩ : {t : ℝ≥0 // 0 < t}) ω := by
        funext ω
        simp [ht]
      rw [hfun]

  let Apos : Set Ω := pastZero ⁻¹' D
  have hApos : MeasurableSet[MeasurableSpace.pi.comap
      (fun ω (t : {t : ℝ≥0 // 0 < t}) => B t.1 ω)] Apos := by
    have hComap : MeasurableSet[MeasurableSpace.comap pastZero inferInstance] Apos :=
      MeasurableSpace.measurableSet_comap.mpr ⟨D, hD, rfl⟩
    exact hPastZeroLe Apos hComap
  have hZero : ∀ᵐ ω ∂P, B 0 ω = 0 :=
    hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hAe : A =ᵐ[P] Apos := by
    filter_upwards [hZero] with ω hω
    have hPath : past ω = pastZero ω := by
      funext t
      by_cases ht : (t : ℝ≥0) = 0
      · have htval : (t : ℝ≥0) = 0 := ht
        simp [past, brownianPastPath, pastZero, htval, hω]
      · simp [past, brownianPastPath, pastZero, ht]
    simp only [Apos, Set.mem_preimage]
    rw [← hAeq]
    exact Iff.of_eq (congrArg (fun path => path ∈ D) hPath)
  exact ⟨Apos, hApos, hAe⟩

/-- Direct zero-one conclusion using only the almost-sure value `B₀=0`
provided by `IsBrownianReal`. This avoids claiming equality of raw sigma
algebras on an incomplete ambient space. -/
theorem bmprop_F0plus_event_zero_one_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hadapt : ∀ t, Measurable (B t))
    (ε : ℕ → ℝ≥0)
    (hεTendsto : Filter.Tendsto (fun n => (ε n : ℝ)) Filter.atTop (𝓝 0))
    (hεPos : ∀ n, 0 < ε n)
    (A : Set Ω)
    (hA : MeasurableSet[bmpropF0plus (MeasureTheory.Filtration.natural B
      (fun t => (hadapt t).stronglyMeasurable))] A) :
    P A = P A * P A := by
  let hStrong : ∀ t, StronglyMeasurable (B t) := fun t =>
    (hadapt t).stronglyMeasurable
  have hIndep := bmprop_F0plus_indep_positive_process hB hadapt ε hεTendsto hεPos
  obtain ⟨Apos, hApos, hAe⟩ :=
    bmprop_F0plus_event_ae_positive_process hB hadapt A hA
  have hFactor := (hIndep.indepSet_of_measurableSet hA hApos).measure_inter_eq_mul
  have hPA : P A = P Apos := MeasureTheory.measure_congr hAe
  have hInterAe : A ∩ Apos =ᵐ[P] A := by
    filter_upwards [hAe] with ω hω
    simp [hω]
  have hInter : P (A ∩ Apos) = P A := MeasureTheory.measure_congr hInterAe
  calc
    P A = P (A ∩ Apos) := hInter.symm
    _ = P A * P Apos := hFactor
    _ = P A * P A := by rw [hPA]

end ProSto.Brownian
