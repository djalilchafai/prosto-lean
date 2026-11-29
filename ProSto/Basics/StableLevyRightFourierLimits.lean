import ProSto.Basics.StableLevyRightFourierNoUpcrossings

/-! Actual finite right limits of scalar Fourier coordinates on the
dense-time filter, derived from finite-grid crossing bounds and the
intrinsic deterministic norm bound of the compensated Fourier factors. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyCountableFourierObservation_norm (α p θ : ℝ) (u : ℕ → ℝ≥0)
    (z : ℕ → ℝ) (i : ℕ) :
    ‖stableLevyCountableFourierObservation α p θ u z i‖ =
      Real.exp (-(u i : ℝ)*(stableLevyContinuousCharacteristicExponent α p θ).re) := by
  simp [stableLevyCountableFourierObservation,Complex.norm_exp,Complex.mul_re]

theorem stableLevyCountableFourierObservation_norm_le (α p θ : ℝ) (u : ℕ → ℝ≥0)
    (z : ℕ → ℝ) (i : ℕ) (T : ℝ≥0) (hi : u i ≤ T) :
    ‖stableLevyCountableFourierObservation α p θ u z i‖ ≤
      Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|) := by
  rw [stableLevyCountableFourierObservation_norm]
  apply Real.exp_le_exp.mpr
  calc
    _ = (u i : ℝ)*(-(stableLevyContinuousCharacteristicExponent α p θ).re) := by ring
    _ ≤ (u i : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) (u i).prop
    _ ≤ _ := mul_le_mul_of_nonneg_right hi (abs_nonneg _)

theorem stableLevy_right_fourier_coordinate_limit (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T t B : ℝ≥0)
    (htB : t < B) (hBT : B ≤ T) (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, L w ≤ ‖w‖)
    (hcross : ∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ n,
      stableLevyCountableGridUpcrossings α p θ u hu0
        (stableLevyCountableCompactGrid u T n) L a b z ≤ K) :
    ∃ c : ℝ, Tendsto (fun i => L (stableLevyCountableFourierObservation α p θ u z i))
      (stableLevyRightTimeFilter u t) (𝓝 c) := by
  let C := Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)
  have hev : ∀ᶠ i in stableLevyRightTimeFilter u t, u i < B :=
    (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).eventually
      (nhdsWithin_le_nhds (Iio_mem_nhds htB))
  have hbound : ∀ᶠ i in stableLevyRightTimeFilter u t,
      |L (stableLevyCountableFourierObservation α p θ u z i)| ≤ C := by
    filter_upwards [hev] with i hi
    let w := stableLevyCountableFourierObservation α p θ u z i
    have hnorm : ‖w‖ ≤ C := stableLevyCountableFourierObservation_norm_le α p θ u z i T (hi.le.trans hBT)
    have hneg : -(L w) ≤ ‖w‖ := by simpa only [map_neg,norm_neg] using hL (-w)
    exact abs_le.mpr ⟨by linarith, (hL w).trans hnorm⟩
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_
    (isBoundedUnder_of_eventually_le (hbound.mono (fun i hi => (le_abs_self _).trans hi)))
    (isBoundedUnder_of_eventually_ge (hbound.mono (fun i hi => (abs_le.mp hi).1)))
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
  obtain ⟨K,hK⟩ := hcross a b (Rat.cast_lt.mp hab)
  exact stableLevy_right_fourier_no_upcrossings α p θ u hu0 z T t B htB hBT L a b hab K hK

end ProSto.Basics
