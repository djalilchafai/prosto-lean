import ProSto.Conditioning.ConditionalKernelRationalRightContinuity
import ProSto.Conditioning.ConditionalKernelLowerEndpointIntegral
import ProSto.Conditioning.ConditionalKernelRationalSimultaneous
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Simultaneous endpoint and distribution-function properties

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1058–1070.
Starting from the Radon–Nikodym densities already attached to rational
half-lines, this file combines their AE monotonicity and right-continuity with
the lower and upper endpoint limits. The endpoint arguments use continuity of
the joint measure on increasing/decreasing half-lines and monotone convergence
for the corresponding density sequences. All conclusions are almost-everywhere
statements for the original RN versions; no conditional kernel is constructed
and no modification on an exceptional set is performed here.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

private noncomputable def lowerRationalDensity (ρ : Measure (F × ℝ)) (n : ℕ) : F → ℝ≥0∞ :=
  jointRationalHalfLineDensity ρ (-(n : ℚ))

private noncomputable def upperRationalDensity (ρ : Measure (F × ℝ)) (n : ℕ) : F → ℝ≥0∞ :=
  jointRationalHalfLineDensity ρ (n : ℚ)

private theorem lowerRationalDensity_antitone_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Antitone (fun n => lowerRationalDensity ρ n y) := by
  have hstep : ∀ n, lowerRationalDensity ρ (n + 1) ≤ᵐ[jointFirstMarginal ρ]
      lowerRationalDensity ρ n := by
    intro n
    apply jointRationalHalfLineDensity_mono_ae ρ
    exact neg_le_neg (by exact_mod_cast (Nat.le_succ n))
  have hall : ∀ᵐ y ∂jointFirstMarginal ρ, ∀ n,
      lowerRationalDensity ρ (n + 1) y ≤ lowerRationalDensity ρ n y := by
    rw [ae_all_iff]
    exact hstep
  filter_upwards [hall] with y hy
  exact antitone_nat_of_succ_le hy

private theorem upperRationalDensity_monotone_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Monotone (fun n => upperRationalDensity ρ n y) := by
  have hstep : ∀ n, upperRationalDensity ρ n ≤ᵐ[jointFirstMarginal ρ]
      upperRationalDensity ρ (n + 1) := by
    intro n
    apply jointRationalHalfLineDensity_mono_ae ρ
    exact_mod_cast (Nat.le_succ n)
  have hall : ∀ᵐ y ∂jointFirstMarginal ρ, ∀ n,
      upperRationalDensity ρ n y ≤ upperRationalDensity ρ (n + 1) y := by
    rw [ae_all_iff]
    exact hstep
  filter_upwards [hall] with y hy
  exact monotone_nat_of_le_succ hy

/-- The RN densities at thresholds `-n` tend to zero almost everywhere. The
integral limit is the continuity-from-above result for the joint law already
proved in `ConditionalKernelLowerEndpointIntegral`; antitone convergence and
Fatou's monotone-limit identity force the pointwise infimum to vanish. -/
theorem jointRationalHalfLineDensity_lowerEndpoint_tendsto_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Tendsto (fun n => lowerRationalDensity ρ n y) atTop (𝓝 0) := by
  let ν := jointFirstMarginal ρ
  let f := lowerRationalDensity ρ
  have hνProb : IsProbabilityMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  letI : IsProbabilityMeasure ν := hνProb
  have hfMeas : ∀ n, Measurable (f n) := by
    intro n
    exact (exists_jointRationalHalfLineDensity ρ (-(n : ℚ))).1
  have hAnti : ∀ᵐ y ∂ν, Antitone (fun n => f n y) := by
    exact lowerRationalDensity_antitone_ae ρ
  have hIntegral : Tendsto (fun n => ∫⁻ y, f n y ∂ν) atTop (𝓝 0) := by
    simpa [f, ν, lowerRationalDensity, jointFirstMarginal] using
      lintegral_jointRationalHalfLineDensity_negNat_tendsto_zero ρ
  have hIntMono : Antitone (fun n => ∫⁻ y, f n y ∂ν) := by
    intro n m hnm
    exact lintegral_mono_ae (hAnti.mono fun y hy => hy hnm)
  have hInfIntegrals : (⨅ n, ∫⁻ y, f n y ∂ν) = 0 := by
    have hTendstoInf := tendsto_atTop_iInf hIntMono
    exact tendsto_nhds_unique hTendstoInf hIntegral
  have hfirstFinite : (∫⁻ y, f 0 y ∂ν) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ y, f 0 y ∂ν) ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ν :=
        lintegral_mono fun y => (exists_jointRationalHalfLineDensity ρ (-(0 : ℚ))).2.1 y
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top
  have hInfIntegral : (∫⁻ y, ⨅ n, f n y ∂ν) = 0 := by
      rw [lintegral_iInf' (μ := ν) (fun n => (hfMeas n).aemeasurable) hAnti
      hfirstFinite, hInfIntegrals]
  have hInfMeas : Measurable (fun y => ⨅ n, f n y) := Measurable.iInf hfMeas
  have hInfZero : (fun y => ⨅ n, f n y) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff hInfMeas).mp hInfIntegral
  filter_upwards [hAnti, hInfZero] with y hy hzero
  have hTendsto := tendsto_atTop_iInf (fun n m hnm => hy hnm)
  rw [hzero] at hTendsto
  exact hTendsto

/-- The RN densities at thresholds `n` tend to one almost everywhere. The
integrals converge to the total joint mass by continuity from below; monotone
convergence identifies the integral of the pointwise supremum, and its value
one forces that supremum to equal one almost everywhere. -/
theorem jointRationalHalfLineDensity_upperEndpoint_tendsto_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Tendsto (fun n => upperRationalDensity ρ n y) atTop (𝓝 1) := by
  let ν := jointFirstMarginal ρ
  let f := upperRationalDensity ρ
  have hνProb : IsProbabilityMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  letI : IsProbabilityMeasure ν := hνProb
  have hfMeas : ∀ n, Measurable (f n) := by
    intro n
    exact (exists_jointRationalHalfLineDensity ρ (n : ℚ)).1
  have hMono : ∀ᵐ y ∂ν, Monotone (fun n => f n y) := by
    exact upperRationalDensity_monotone_ae ρ
  have hIntegral : Tendsto (fun n => ∫⁻ y, f n y ∂ν) atTop (𝓝 1) := by
    let s : ℕ → Set (F × ℝ) := fun n => Set.univ ×ˢ Set.Iic (n : ℝ)
    have hsMeas : ∀ n, MeasurableSet (s n) := fun _ =>
      MeasurableSet.univ.prod measurableSet_Iic
    have hsMono : Monotone s := by
      intro n m hnm p hp
      simp only [s, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Iic] at hp ⊢
      exact hp.trans (by exact_mod_cast hnm)
    have hsUnion : (⋃ n, s n) = Set.univ := by
      ext p
      constructor
      · intro _
        simp
      · intro _
        obtain ⟨n, hn⟩ := exists_nat_gt p.2
        apply Set.mem_iUnion.mpr
        refine ⟨n, ?_⟩
        exact ⟨trivial, le_of_lt (by exact_mod_cast hn)⟩
    have hmeasure : Tendsto (fun n => ρ (s n)) atTop (𝓝 1) := by
      have h' : Tendsto (fun n => ρ (s n)) atTop
          (𝓝 (ρ (⋃ n, s n))) := by
        convert tendsto_measure_iUnion_atTop (μ := ρ) hsMono using 1 <;> rfl
      rw [hsUnion] at h'
      simpa using h'
    have hterm (n : ℕ) : (∫⁻ y, f n y ∂ν) = ρ (s n) := by
      have hdensity := exists_jointRationalHalfLineDensity ρ (n : ℚ)
      simpa [f, upperRationalDensity, ν, jointFirstMarginal, s] using
        (hdensity.2.2 Set.univ MeasurableSet.univ).symm
    exact hmeasure.congr' (Filter.Eventually.of_forall fun n => (hterm n).symm)
  have hIntMono : Monotone (fun n => ∫⁻ y, f n y ∂ν) := by
    intro n m hnm
    exact lintegral_mono_ae (hMono.mono fun y hy => hy hnm)
  have hSupInt : (∫⁻ y, ⨆ n, f n y ∂ν) = 1 := by
    calc
      (∫⁻ y, ⨆ n, f n y ∂ν) = ⨆ n, ∫⁻ y, f n y ∂ν :=
        lintegral_iSup_ae hfMeas (fun n => hMono.mono fun y hy => hy (Nat.le_succ n))
      _ = 1 := by
        have hSupTendsto := tendsto_atTop_iSup hIntMono
        exact tendsto_nhds_unique hSupTendsto hIntegral
  have hSupMeas : Measurable (fun y => ⨆ n, f n y) := Measurable.iSup hfMeas
  have hSupLe : (fun y => ⨆ n, f n y) ≤ᵐ[ν] 1 := by
    apply ae_of_all
    intro y
    apply iSup_le
    intro n
    exact (exists_jointRationalHalfLineDensity ρ (n : ℚ)).2.1 y
  have hSupFinite : (∫⁻ y, ⨆ n, f n y ∂ν) ≠ ∞ := by
    rw [hSupInt]
    simp
  have hSupEq : (fun y => ⨆ n, f n y) =ᵐ[ν] 1 := by
    apply ae_eq_of_ae_le_of_lintegral_le hSupLe hSupFinite
      measurable_const.aemeasurable
    rw [hSupInt]
    simp
  filter_upwards [hMono, hSupEq] with y hy hSupEqY
  have hTendsto := tendsto_atTop_iSup (fun n m hnm => hy hnm)
  rw [hSupEqY] at hTendsto
  exact hTendsto

/-- Monotonicity extends the lower endpoint limit from the cofinal sequence
`-n` to all rational thresholds tending to `-∞`. -/
theorem jointRationalHalfLineDensity_tendsto_atBot_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Tendsto (fun r : ℚ => jointRationalHalfLineDensity ρ r y) atBot (𝓝 0) := by
  have hSeq := jointRationalHalfLineDensity_lowerEndpoint_tendsto_ae ρ
  have hMono : ∀ᵐ y ∂jointFirstMarginal ρ,
      Monotone (fun r : ℚ => jointRationalHalfLineDensity ρ r y) := by
    have hPairs := rational_pair_properties_simultaneously
      (ν := jointFirstMarginal ρ)
      (fun r s y => r ≤ s → jointRationalHalfLineDensity ρ r y ≤
        jointRationalHalfLineDensity ρ s y)
      (fun r s => by
        by_cases hrs : r ≤ s
        · filter_upwards [jointRationalHalfLineDensity_mono_ae ρ hrs] with y hy
          exact fun _ => hy
        · exact ae_of_all _ fun _ h => (hrs h).elim)
    filter_upwards [hPairs] with y hy
    exact fun r s hrs => hy r s hrs
  filter_upwards [hSeq, hMono] with y hySeq hyMono
  have hNegSeq : Tendsto (fun n : ℕ =>
      jointRationalHalfLineDensity ρ (-(n : ℚ)) y) atTop (𝓝 0) := by
    simpa [lowerRationalDensity] using hySeq
  have hAnti : Antitone (fun q : ℚ => jointRationalHalfLineDensity ρ (-q) y) := by
    intro q q' hqq'
    exact hyMono (neg_le_neg hqq')
  have hNegQ : Tendsto (fun q : ℚ =>
      jointRationalHalfLineDensity ρ (-q) y) atTop (𝓝 0) :=
    (ENNReal.tendsto_atTop_zero_iff_le_of_antitone hAnti).2 fun ε hε => by
      obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp hNegSeq) ε hε
      exact ⟨N, hN N le_rfl⟩
  exact tendsto_comp_neg_atTop_iff.mp hNegQ

/-- Monotonicity extends the upper endpoint limit from the cofinal sequence
`n` to all rational thresholds tending to `+∞`. -/
theorem jointRationalHalfLineDensity_tendsto_atTop_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      Tendsto (fun r : ℚ => jointRationalHalfLineDensity ρ r y) atTop (𝓝 1) := by
  have hSeq := jointRationalHalfLineDensity_upperEndpoint_tendsto_ae ρ
  have hMono : ∀ᵐ y ∂jointFirstMarginal ρ,
      Monotone (fun r : ℚ => jointRationalHalfLineDensity ρ r y) := by
    have hPairs := rational_pair_properties_simultaneously
      (ν := jointFirstMarginal ρ)
      (fun r s y => r ≤ s → jointRationalHalfLineDensity ρ r y ≤
        jointRationalHalfLineDensity ρ s y)
      (fun r s => by
        by_cases hrs : r ≤ s
        · filter_upwards [jointRationalHalfLineDensity_mono_ae ρ hrs] with y hy
          exact fun _ => hy
        · exact ae_of_all _ fun _ h => (hrs h).elim)
    filter_upwards [hPairs] with y hy
    exact fun r s hrs => hy r s hrs
  filter_upwards [hSeq, hMono] with y hySeq hyMono
  have hNat : Tendsto (fun n : ℕ =>
      jointRationalHalfLineDensity ρ (n : ℚ) y) atTop (𝓝 1) := by
    simpa [upperRationalDensity] using hySeq
  rw [ENNReal.tendsto_atTop (by simp : (1 : ℝ≥0∞) ≠ ⊤)]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop (by simp : (1 : ℝ≥0∞) ≠ ⊤)).mp hNat ε hε
  refine ⟨N, fun r hr => ?_⟩
  have hN' := hN N le_rfl
  constructor
  · exact hN'.1.trans (hyMono hr)
  · have hle : jointRationalHalfLineDensity ρ r y ≤ 1 :=
      (exists_jointRationalHalfLineDensity ρ r).2.1 y
    exact hle.trans (by simp)

/-- All rational distribution-function properties needed by the source hold
simultaneously almost everywhere: monotonicity, rational right-continuity, and
the two endpoint limits. The measure-null exceptional set is a countable
union, matching the order of the source argument. -/
theorem jointRationalHalfLineDensity_distribution_properties_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] :
    ∀ᵐ y ∂jointFirstMarginal ρ,
      (∀ r s : ℚ, r ≤ s →
        jointRationalHalfLineDensity ρ r y ≤ jointRationalHalfLineDensity ρ s y) ∧
      (∀ r : ℚ, jointRationalHalfLineDensity ρ r y =
        rationalHalfLineDensityInfAbove ρ r y) ∧
      Tendsto (fun r : ℚ => jointRationalHalfLineDensity ρ r y) atBot (𝓝 0) ∧
      Tendsto (fun r : ℚ => jointRationalHalfLineDensity ρ r y) atTop (𝓝 1) := by
  have hMono : ∀ r s : ℚ, ∀ᵐ y ∂jointFirstMarginal ρ,
      r ≤ s → jointRationalHalfLineDensity ρ r y ≤ jointRationalHalfLineDensity ρ s y := by
    intro r s
    by_cases hrs : r ≤ s
    · filter_upwards [jointRationalHalfLineDensity_mono_ae ρ hrs] with y hy
      exact fun _ => hy
    · exact ae_of_all _ fun _ h => (hrs h).elim
  have hMonoAll := rational_pair_properties_simultaneously
    (ν := jointFirstMarginal ρ)
    (fun r s y => r ≤ s → jointRationalHalfLineDensity ρ r y ≤
      jointRationalHalfLineDensity ρ s y) hMono
  have hRight : ∀ᵐ y ∂jointFirstMarginal ρ, ∀ r : ℚ,
      jointRationalHalfLineDensity ρ r y = rationalHalfLineDensityInfAbove ρ r y := by
    apply rational_properties_simultaneously
    intro r
    exact jointRationalHalfLineDensity_eq_iInf_above_ae ρ r
  have hLower := jointRationalHalfLineDensity_tendsto_atBot_ae ρ
  have hUpper := jointRationalHalfLineDensity_tendsto_atTop_ae ρ
  filter_upwards [hMonoAll, hRight, hLower, hUpper] with y hmono hright hlower hupper
  exact ⟨hmono, hright, hlower, hupper⟩

end ProSto.Conditioning
