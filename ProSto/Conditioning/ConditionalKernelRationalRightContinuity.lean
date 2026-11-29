import ProSto.Conditioning.ConditionalKernelRationalMonotonicity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.Rat

/-!
# Right continuity of rational conditional distribution densities

Source: `ch-conditionnement.tex`, proof of `loicond`, the right-continuity
property in the simultaneous-version paragraph (around lines 1050–1057).
For a fixed rational `r`, the submeasures at rational thresholds decreasing
to `r` decrease to the submeasure at `r`. Their Radon–Nikodym densities
therefore have infimum equal almost everywhere to the density at `r`.
Monotonicity then identifies this sequential infimum with the infimum over
all rational thresholds strictly above `r`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F]

/-- A rational sequence approaching `r` from above. -/
def rationalThresholdAbove (r : ℚ) (n : ℕ) : ℚ := r + 1 / (n + 1 : ℚ)

private theorem rationalThresholdAbove_gt (r : ℚ) (n : ℕ) :
    r < rationalThresholdAbove r n := by
  dsimp [rationalThresholdAbove]
  have hpos : 0 < (1 : ℚ) / (n + 1 : ℚ) := by positivity
  linarith

private theorem rationalThresholdAbove_antitone (r : ℚ) :
    Antitone (rationalThresholdAbove r) := by
  intro n m hnm
  dsimp [rationalThresholdAbove]
  have hden : (n + 1 : ℚ) ≤ m + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hinv : (1 : ℚ) / (m + 1 : ℚ) ≤ 1 / (n + 1 : ℚ) := by
    apply one_div_le_one_div_of_le
    · positivity
    · exact hden
  linarith

private theorem rationalThresholdAbove_tendsto (r : ℚ) :
    Tendsto (rationalThresholdAbove r) atTop (𝓝 r) := by
  change Tendsto (fun n : ℕ => r + 1 / (n + 1 : ℚ)) atTop (𝓝 r)
  simpa only [add_zero] using tendsto_const_nhds.add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℚ))

/-- The clipped density at `r` is almost everywhere the infimum of the
densities along the sequence of rational thresholds approaching from above. -/
private theorem jointRationalHalfLineDensity_eq_iInf_seq_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (r : ℚ) :
    jointRationalHalfLineDensity ρ r =ᵐ[jointFirstMarginal ρ]
      fun y => ⨅ n : ℕ,
        jointRationalHalfLineDensity ρ (rationalThresholdAbove r n) y := by
  let ν : Measure F := jointFirstMarginal ρ
  let f : ℕ → F → ℝ≥0∞ := fun n y =>
    jointRationalHalfLineDensity ρ (rationalThresholdAbove r n) y
  let g : F → ℝ≥0∞ := fun y => ⨅ n, f n y
  have hνFinite : IsFiniteMeasure ν := by
    dsimp [ν, jointFirstMarginal]
    infer_instance
  letI : IsFiniteMeasure ν := hνFinite
  have hfMeas : ∀ n, Measurable (f n) := by
    intro n
    exact (exists_jointRationalHalfLineDensity ρ (rationalThresholdAbove r n)).1
  have hSeqAntiAE : ∀ᵐ y ∂ν, Antitone (fun n => f n y) := by
    have hAdjacent : ∀ᵐ y ∂ν, ∀ n, f (n + 1) y ≤ f n y := by
      rw [ae_all_iff]
      intro n
      exact jointRationalHalfLineDensity_mono_ae ρ
        (rationalThresholdAbove_antitone r (Nat.le_succ n))
    filter_upwards [hAdjacent] with y hy
    exact antitone_nat_of_succ_le hy
  have hGMeas : Measurable g := by
    dsimp [g]
    exact Measurable.iInf hfMeas
  have hA (B : Set F) (hB : MeasurableSet B) :
      ∫⁻ y in B, g y ∂ν = jointRationalHalfLineSubmeasure ρ r B := by
    let μB : Measure F := ν.restrict B
    have hBound0 : ∀ y, f 0 y ≤ 1 := by
      intro y
      exact (exists_jointRationalHalfLineDensity ρ (rationalThresholdAbove r 0)).2.1 y
    have hfin_le : ∫⁻ y, f 0 y ∂μB ≤ ν B := by
      calc
        ∫⁻ y, f 0 y ∂μB = ∫⁻ y in B, f 0 y ∂ν := by
          simp [μB, MeasureTheory.setLIntegral_univ]
        _ ≤ ∫⁻ y in B, (1 : ℝ≥0∞) ∂ν := by
          exact setLIntegral_mono measurable_const (fun y _ => hBound0 y)
        _ = ν B := by simp
    have hfin : ∫⁻ y, f 0 y ∂μB ≠ ∞ := by
      apply ne_of_lt
      exact lt_of_le_of_lt hfin_le (measure_lt_top ν B)
    have hLinInf :
        (∫⁻ y in B, g y ∂ν) =
          ⨅ n, ∫⁻ y in B, f n y ∂ν := by
      have hSeqAntiAEB : ∀ᵐ y ∂μB, Antitone (fun n => f n y) :=
        hSeqAntiAE.filter_mono (ae_mono Measure.restrict_le_self)
      have h := lintegral_iInf' (μ := μB) (fun n => (hfMeas n).aemeasurable)
        hSeqAntiAEB hfin
      simpa [g, μB, MeasureTheory.setLIntegral_univ] using h
    have hTerm (n : ℕ) :
        (∫⁻ y in B, f n y ∂ν) = jointRationalHalfLineSubmeasure
          ρ (rationalThresholdAbove r n) B := by
      have hDensity := exists_jointRationalHalfLineDensity ρ (rationalThresholdAbove r n)
      calc
        (∫⁻ y in B, f n y ∂ν) =
            ρ (B ×ˢ Set.Iic ((rationalThresholdAbove r n : ℚ) : ℝ)) :=
              (hDensity.2.2 B hB).symm
        _ = jointRationalHalfLineSubmeasure ρ (rationalThresholdAbove r n) B :=
              (jointRationalHalfLineSubmeasure_apply ρ _ hB).symm
    let A : ℕ → Set (F × ℝ) := fun n =>
      B ×ˢ Set.Iic ((rationalThresholdAbove r n : ℚ) : ℝ)
    have hAMeas : ∀ n, MeasurableSet (A n) := by
      intro n
      exact hB.prod (measurableSet_Iic)
    have hAAnti : Antitone A := by
      intro n m hnm p hp
      simp only [A, Set.mem_prod, Set.mem_Iic] at hp ⊢
      exact ⟨hp.1, le_trans hp.2 (by
        exact_mod_cast rationalThresholdAbove_antitone r hnm)⟩
    have hAInter : (⋂ n, A n) = B ×ˢ Set.Iic (r : ℝ) := by
      ext p
      simp only [A, Set.mem_iInter, Set.mem_prod, Set.mem_Iic]
      constructor
      · intro hp
        refine ⟨(hp 0).1, ?_⟩
        have hqReal : Tendsto
            (fun n => (rationalThresholdAbove r n : ℝ)) atTop (𝓝 (r : ℝ)) :=
          (Rat.continuous_coe_real.tendsto r).comp (rationalThresholdAbove_tendsto r)
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hqReal
          (Eventually.of_forall fun n => (hp n).2)
      · rintro ⟨hpB, hpR⟩ n
        refine ⟨hpB, hpR.trans ?_⟩
        exact_mod_cast (rationalThresholdAbove_gt r n).le
    have hAFinite : ∃ n, ρ (A n) ≠ ∞ := by
      refine ⟨0, ?_⟩
      exact (measure_lt_top ρ (A 0)).ne
    have hCont : Tendsto (fun n => ρ (A n)) atTop
        (𝓝 (ρ (B ×ˢ Set.Iic (r : ℝ)))) := by
      have h := tendsto_measure_iInter_atTop (μ := ρ) (s := A)
        (fun n => (hAMeas n).nullMeasurableSet) hAAnti hAFinite
      change Tendsto (fun n => ρ (A n)) atTop (𝓝 (ρ (⋂ n, A n))) at h
      rw [hAInter] at h
      exact h
    have hMeasures : Tendsto
        (fun n => jointRationalHalfLineSubmeasure ρ (rationalThresholdAbove r n) B)
        atTop (𝓝 (jointRationalHalfLineSubmeasure ρ r B)) := by
      have hEqSeq : (fun n => jointRationalHalfLineSubmeasure ρ
          (rationalThresholdAbove r n) B) = fun n => ρ (A n) := by
        funext n
        simpa [A] using jointRationalHalfLineSubmeasure_apply ρ _ hB
      have hEqLimit : jointRationalHalfLineSubmeasure ρ r B = ρ (B ×ˢ Set.Iic (r : ℝ)) :=
        jointRationalHalfLineSubmeasure_apply ρ r hB
      rw [hEqSeq, hEqLimit]
      exact hCont
    have hMeasuresAnti : Antitone
        (fun n => jointRationalHalfLineSubmeasure ρ
          (rationalThresholdAbove r n) B) := by
      intro n m hnm
      exact (jointRationalHalfLineSubmeasure_mono ρ
        (rationalThresholdAbove_antitone r hnm)) B
    have hMeasuresInf :
        (⨅ n, jointRationalHalfLineSubmeasure ρ
          (rationalThresholdAbove r n) B) = jointRationalHalfLineSubmeasure ρ r B := by
      have hInfTendsto : Tendsto
          (fun n => jointRationalHalfLineSubmeasure ρ
            (rationalThresholdAbove r n) B) atTop
          (𝓝 (⨅ n, jointRationalHalfLineSubmeasure ρ
            (rationalThresholdAbove r n) B)) :=
        tendsto_atTop_iInf hMeasuresAnti
      exact tendsto_nhds_unique hInfTendsto hMeasures
    rw [hLinInf]
    calc
      (⨅ n, ∫⁻ y in B, f n y ∂ν) =
          ⨅ n, jointRationalHalfLineSubmeasure ρ (rationalThresholdAbove r n) B := by
            apply iInf_congr
            intro n
            exact hTerm n
      _ = jointRationalHalfLineSubmeasure ρ r B := hMeasuresInf
  have hEqSetIntegrals (B : Set F) (hB : MeasurableSet B) :
      (∫⁻ y in B, g y ∂ν) =
        ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂ν := by
    rw [hA B hB]
    have hDensity := exists_jointRationalHalfLineDensity ρ r
    exact (jointRationalHalfLineSubmeasure_apply ρ r hB).trans (hDensity.2.2 B hB)
  letI : SigmaFinite ν := inferInstance
  have hDensityMeas : Measurable (jointRationalHalfLineDensity ρ r) :=
    (exists_jointRationalHalfLineDensity ρ r).1
  have hEq : g =ᵐ[ν] jointRationalHalfLineDensity ρ r :=
    ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hGMeas hDensityMeas
      (fun B hB _ => hEqSetIntegrals B hB)
  filter_upwards [hEq] with y hy
  exact hy.symm

/-- Infimum of the rational half-line densities over thresholds strictly
above `r`. -/
noncomputable def rationalHalfLineDensityInfAbove
    (ρ : Measure (F × ℝ)) (r : ℚ) : F → ℝ≥0∞ :=
  fun y => ⨅ q : {q : ℚ // r < q}, jointRationalHalfLineDensity ρ q.1 y

private theorem rationalThresholdAbove_cofinal (r q : ℚ) (hrq : r < q) :
    ∃ n, rationalThresholdAbove r n < q := by
  have hEventually : ∀ᶠ n : ℕ in atTop, rationalThresholdAbove r n < q :=
    (rationalThresholdAbove_tendsto r).eventually (Iio_mem_nhds hrq)
  exact hEventually.exists

/-- For each rational `r`, the density `f_r` equals almost everywhere the
infimum of `f_q` over all rational `q > r`, by continuity from above of the
submeasures and the previously proved pairwise monotonicity. -/
theorem jointRationalHalfLineDensity_eq_iInf_above_ae
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (r : ℚ) :
    jointRationalHalfLineDensity ρ r =ᵐ[jointFirstMarginal ρ]
      rationalHalfLineDensityInfAbove ρ r := by
  let ν : Measure F := jointFirstMarginal ρ
  let fSeq : F → ℝ≥0∞ := fun y => ⨅ n : ℕ,
    jointRationalHalfLineDensity ρ (rationalThresholdAbove r n) y
  let fAbove : F → ℝ≥0∞ := rationalHalfLineDensityInfAbove ρ r
  have hSeqEq : jointRationalHalfLineDensity ρ r =ᵐ[ν] fSeq :=
    jointRationalHalfLineDensity_eq_iInf_seq_ae ρ r
  have hEach : ∀ q : {q : ℚ // r < q}, fSeq ≤ᵐ[ν]
      jointRationalHalfLineDensity ρ q.1 := by
    intro q
    obtain ⟨n, hn⟩ := rationalThresholdAbove_cofinal r q.1 q.2
    have hmono := jointRationalHalfLineDensity_mono_ae ρ hn.le
    filter_upwards [hmono] with y hy
    exact (iInf_le (fun n => jointRationalHalfLineDensity ρ
      (rationalThresholdAbove r n) y) n).trans hy
  have hSeqLeAbove : fSeq ≤ᵐ[ν] fAbove := by
    have hAll : ∀ᵐ y ∂ν, ∀ q : {q : ℚ // r < q},
        fSeq y ≤ jointRationalHalfLineDensity ρ q.1 y := ae_all_iff.mpr hEach
    filter_upwards [hAll] with y hy
    exact le_iInf hy
  have hAboveLeSeq : fAbove ≤ᵐ[ν] fSeq := by
    apply ae_of_all
    intro y
    change (⨅ q : {q : ℚ // r < q}, jointRationalHalfLineDensity ρ q.1 y) ≤
      ⨅ n : ℕ, jointRationalHalfLineDensity ρ (rationalThresholdAbove r n) y
    apply le_iInf
    intro n
    exact iInf_le (fun q : {q : ℚ // r < q} =>
      jointRationalHalfLineDensity ρ q.1 y)
      ⟨rationalThresholdAbove r n, rationalThresholdAbove_gt r n⟩
  have hSeqAbove : fSeq =ᵐ[ν] fAbove := by
    filter_upwards [hSeqLeAbove, hAboveLeSeq] with y hy₁ hy₂
    exact le_antisymm hy₁ hy₂
  filter_upwards [hSeqEq, hSeqAbove] with y hy₁ hy₂
  exact hy₁.trans hy₂

end ProSto.Conditioning
