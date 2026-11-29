import ProSto.Gaussian.CochranSquareNormalNegativeHalf

/-!
# The square of a standard normal has the Gamma(1/2, 1/2) law

Source: `ch-gaussiennes.tex:308–312`, the one-coordinate base case for the
chi-square/Gamma recurrence. This module recombines the previously derived
positive and negative change-of-variables identities. The remaining fiber at
zero is null for Lebesgue measure, and the target Gamma density vanishes on
the nonpositive half-line.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Gaussian

private def squarePreimage (B : Set ℝ) : Set ℝ := (fun x : ℝ => x ^ 2) ⁻¹' B

private theorem squarePreimage_partition (B : Set ℝ) :
    squarePreimage B =
      (squarePreimage B ∩ Ioi (0 : ℝ)) ∪
        ((squarePreimage B ∩ Iio (0 : ℝ)) ∪ (squarePreimage B ∩ {0})) := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [squarePreimage]
  · have hxlt : x < 0 ∨ 0 < x := lt_or_gt_of_ne hx
    simp only [squarePreimage, Set.mem_preimage, Set.mem_inter_iff,
      Set.mem_union, Set.mem_Ioi, Set.mem_Iio,
      Set.mem_singleton_iff]
    rcases hxlt with hxlt | hxgt
    · simp_all [hxlt, hx]
    · simp_all [hxgt, hx]

private theorem disjoint_squarePositive_negative (B : Set ℝ) :
    Disjoint (squarePreimage B ∩ Ioi (0 : ℝ))
      (squarePreimage B ∩ Iio (0 : ℝ)) := by
  refine disjoint_left.mpr ?_
  intro x hxP hxN
  have hxpos : 0 < x := hxP.2
  have hxneg : x < 0 := hxN.2
  linarith

private theorem disjoint_squarePositive_zero (B : Set ℝ) :
    Disjoint (squarePreimage B ∩ Ioi (0 : ℝ)) (squarePreimage B ∩ {0}) := by
  refine disjoint_left.mpr ?_
  intro x hxP hxZ
  have hxpos : 0 < x := hxP.2
  have hxzero : x = 0 := hxZ.2
  linarith

private theorem disjoint_squareNegative_zero (B : Set ℝ) :
    Disjoint (squarePreimage B ∩ Iio (0 : ℝ)) (squarePreimage B ∩ {0}) := by
  refine disjoint_left.mpr ?_
  intro x hxN hxZ
  have hxneg : x < 0 := hxN.2
  have hxzero : x = 0 := hxZ.2
  linarith

private theorem squareZeroFiber_volume_eq_zero (B : Set ℝ) :
    volume (squarePreimage B ∩ {0}) = 0 := by
  apply measure_mono_null (inter_subset_right)
  simp

private theorem gammaPDF_eq_zero_of_nonpos {y : ℝ} (hy : y ≤ 0) :
    gammaPDF (1 / 2) (1 / 2) y = 0 := by
  by_cases hneg : y < 0
  · exact gammaPDF_of_neg hneg
  · have hy0 : y = 0 := le_antisymm hy (le_of_not_gt hneg)
    subst y
    norm_num [gammaPDF, gammaPDFReal, Real.zero_rpow]

private theorem gammaIntegral_supported_on_positive
    (B : Set ℝ) (hB : MeasurableSet B) :
    ∫⁻ y in B, gammaPDF (1 / 2) (1 / 2) y =
      ∫⁻ y in B ∩ Ioi (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y := by
  have hPartition : B = (B ∩ Ioi (0 : ℝ)) ∪ (B ∩ Iic (0 : ℝ)) := by
    ext y
    by_cases hy : 0 < y
    · simp [hy]
    · simp [not_lt.mp hy]
  have hDisj : Disjoint (B ∩ Ioi (0 : ℝ)) (B ∩ Iic (0 : ℝ)) := by
    refine disjoint_left.mpr ?_
    intro y hyP hyN
    have hypos : 0 < y := hyP.2
    have hyNonpos : y ≤ 0 := hyN.2
    linarith
  have hNegZero :
      ∫⁻ y in B ∩ Iic (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem (hB.inter measurableSet_Iic)] with y hy
    exact gammaPDF_eq_zero_of_nonpos hy.2
  calc
    ∫⁻ y in B, gammaPDF (1 / 2) (1 / 2) y =
        ∫⁻ y in (B ∩ Ioi (0 : ℝ)) ∪ (B ∩ Iic (0 : ℝ)),
          gammaPDF (1 / 2) (1 / 2) y := by rw [← hPartition]
    _ = (∫⁻ y in B ∩ Ioi (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y) +
        ∫⁻ y in B ∩ Iic (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y :=
          lintegral_union (hB.inter measurableSet_Iic) hDisj
    _ = ∫⁻ y in B ∩ Ioi (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y := by rw [hNegZero, add_zero]

private theorem twice_halfGamma_integral
    (B : Set ℝ) (hB : MeasurableSet B) :
    (∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2)) +
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) =
      ∫⁻ y in B ∩ Ioi (0 : ℝ), gammaPDF (1 / 2) (1 / 2) y := by
  have hPointwise :
      (fun y : ℝ => ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) +
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2)) =ᵐ[
          volume.restrict (B ∩ Ioi (0 : ℝ))]
      (fun y => gammaPDF (1 / 2) (1 / 2) y) := by
    filter_upwards [ae_restrict_mem (hB.inter measurableSet_Ioi)] with y hy
    have hypos : 0 < y := hy.2
    have hnonneg := gammaPDFReal_nonneg (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) y
    have hAdd := ENNReal.ofReal_add (div_nonneg hnonneg (by norm_num : (0:ℝ) ≤ 2))
      (div_nonneg hnonneg (by norm_num : (0:ℝ) ≤ 2))
    have hReal : gammaPDFReal (1 / 2) (1 / 2) y / 2 +
        gammaPDFReal (1 / 2) (1 / 2) y / 2 =
        gammaPDFReal (1 / 2) (1 / 2) y := by ring
    rw [← hAdd, hReal]
    simpa [gammaPDF]
  have hf : AEMeasurable
      (fun y : ℝ => ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2))
      (volume.restrict (B ∩ Ioi (0 : ℝ))) := by fun_prop
  rw [← lintegral_add_left' (μ := volume.restrict (B ∩ Ioi (0 : ℝ))) hf]
  exact lintegral_congr_ae hPointwise

/-- The square pushforward of a standard normal is the Gamma law with shape
and rate one half. This is obtained by summing the two inverse branches; the
single point zero contributes no Lebesgue mass. -/
theorem standardNormalSquareLaw_eq_gammaMeasure :
    (gaussianReal 0 1).map (fun z : ℝ => z ^ 2) =
      gammaMeasure (1 / 2) (1 / 2) := by
  classical
  apply Measure.ext
  intro B hB
  have hPreimage : MeasurableSet (squarePreimage B) := hB.preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) hB]
  rw [gaussianReal_of_var_ne_zero (μ := (0 : ℝ)) (v := (1 : NNReal)) (by norm_num)]
  change (volume.withDensity (gaussianPDF 0 1)) (squarePreimage B) = _
  rw [withDensity_apply _ hPreimage]
  rw [gammaMeasure, withDensity_apply _ hB]
  let P := squarePreimage B ∩ Ioi (0 : ℝ)
  let N := squarePreimage B ∩ Iio (0 : ℝ)
  let Z := squarePreimage B ∩ {0}
  have hPmeas : MeasurableSet P := by dsimp [P]; exact hPreimage.inter measurableSet_Ioi
  have hNmeas : MeasurableSet N := by dsimp [N]; exact hPreimage.inter measurableSet_Iio
  have hZmeas : MeasurableSet Z := by
    dsimp [Z]
    exact hPreimage.inter (measurableSet_singleton (0 : ℝ))
  have hUnion : squarePreimage B = P ∪ (N ∪ Z) := by
    simpa [P, N, Z] using squarePreimage_partition B
  have hNull : volume Z = 0 := by
    dsimp [Z]
    apply measure_mono_null (inter_subset_right)
    simp
  have hZrestrict : volume.restrict Z = 0 := Measure.restrict_zero_set hNull
  have hZint : ∫⁻ z in Z, gaussianPDF 0 1 z = 0 := by
    change ∫⁻ z, gaussianPDF 0 1 z ∂(volume.restrict Z) = 0
    rw [hZrestrict]
    simp
  have hDisjPN : Disjoint P N := by
    simpa [P, N] using disjoint_squarePositive_negative B
  have hDisjPZ : Disjoint P Z := by
    simpa [P, Z] using disjoint_squarePositive_zero B
  have hDisjNZ : Disjoint N Z := by
    simpa [N, Z] using disjoint_squareNegative_zero B
  have hDisjP_NZ : Disjoint P (N ∪ Z) := by
    refine disjoint_left.mpr ?_
    intro z hzP hzNZ
    rcases hzNZ with hzN | hzZ
    · have hzpos : 0 < z := hzP.2
      have hzneg : z < 0 := hzN.2
      linarith
    · have hzpos : 0 < z := hzP.2
      have hzero : z = 0 := hzZ.2
      linarith
  have hSourceSplit :
      ∫⁻ z in squarePreimage B, gaussianPDF 0 1 z =
        (∫⁻ z in P, gaussianPDF 0 1 z) + (∫⁻ z in N, gaussianPDF 0 1 z) := by
    rw [hUnion, lintegral_union (hNmeas.union hZmeas) hDisjP_NZ,
      lintegral_union hZmeas hDisjNZ, hZint, add_zero]
  have hPos := lintegral_gaussianPDF_square_preimage_Ioi_eq_halfGamma B hB
  have hNeg := lintegral_gaussianPDF_square_preimage_Iio_eq_halfGamma B hB
  have hPos' : ∫⁻ z in P, gaussianPDF 0 1 z =
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := by
    convert hPos using 1 <;> rfl
  have hNeg' : ∫⁻ z in N, gaussianPDF 0 1 z =
      ∫⁻ y in B ∩ Ioi (0 : ℝ),
        ENNReal.ofReal (gammaPDFReal (1 / 2) (1 / 2) y / 2) := by
    convert hNeg using 1 <;> rfl
  rw [hSourceSplit, hPos', hNeg', twice_halfGamma_integral B hB,
    gammaIntegral_supported_on_positive B hB]

end ProSto.Gaussian
