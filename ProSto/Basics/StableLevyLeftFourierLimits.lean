import ProSto.Basics.StableLevyRightFourierLimits
import ProSto.Basics.StableLevyLeftOscillationWitness

/-! Finite left limits of actual countable-time Fourier coordinates,
derived from chronological crossing counts rather than a regularity input. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyLeftTimeFilter (u : ℕ → ℝ≥0) (t : ℝ≥0) : Filter ℕ :=
  Filter.comap u (𝓝[Iio t] t)

theorem stableLevy_left_fourier_no_upcrossings (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T A t : ℝ≥0)
    (hAt : A < t) (htT : t ≤ T) (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (hab : a < b) (K : ℕ)
    (hK : ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
      (stableLevyCountableCompactGrid u T n) L a b z ≤ K) :
    ¬((∃ᶠ i in stableLevyLeftTimeFilter u t, L (stableLevyCountableFourierObservation α p θ u z i) < a) ∧
      ∃ᶠ i in stableLevyLeftTimeFilter u t, b < L (stableLevyCountableFourierObservation α p θ u z i)) := by
  rintro ⟨hlo,hhi⟩
  have hlow (c : ℝ≥0) (hcA : A ≤ c) (hct : c < t) : ∃ i, c < u i ∧ u i < t ∧
      L (stableLevyCountableFourierObservation α p θ u z i) ≤ a := by
    have hev : ∀ᶠ i in stableLevyLeftTimeFilter u t, c < u i ∧ u i < t :=
      (tendsto_comap : Tendsto u (stableLevyLeftTimeFilter u t) (𝓝[Iio t] t)).eventually (Ioo_mem_nhdsLT hct)
    rcases (hlo.and_eventually hev).exists with ⟨i,hi,hit⟩
    exact ⟨i,hit.1,hit.2,hi.le⟩
  have hhigh (c : ℝ≥0) (hcA : A ≤ c) (hct : c < t) : ∃ i, c < u i ∧ u i < t ∧
      b ≤ L (stableLevyCountableFourierObservation α p θ u z i) := by
    have hev : ∀ᶠ i in stableLevyLeftTimeFilter u t, c < u i ∧ u i < t :=
      (tendsto_comap : Tendsto u (stableLevyLeftTimeFilter u t) (𝓝[Iio t] t)).eventually (Ioo_mem_nhdsLT hct)
    rcases (hhi.and_eventually hev).exists with ⟨i,hi,hit⟩
    exact ⟨i,hit.1,hit.2,hi.le⟩
  obtain ⟨l,r,hpair,horder⟩ := stableLevy_left_oscillation_crossing_witness u
    (fun i => L (stableLevyCountableFourierObservation α p θ u z i)) A t hAt a b hlow hhigh (K+1)
  have hk := stableLevy_ordered_fourier_crossing_witness_le_grid_bound α p θ u hu0 z T L a b hab K hK
    (K+1) l r (fun j hj => (hpair j hj).2.1)
    (fun j hj => (hpair j hj).2.2.1.le.trans htT) horder
    (fun j hj => (hpair j hj).2.2.2.1) (fun j hj => (hpair j hj).2.2.2.2)
  exact Nat.not_succ_le_self K hk

theorem stableLevy_left_fourier_coordinate_limit (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T A t : ℝ≥0)
    (hAt : A < t) (htT : t ≤ T) (L : ℂ →L[ℝ] ℝ) (hL : ∀ w, L w ≤ ‖w‖)
    (hcross : ∀ a b : ℚ, a < b → ∃ K : ℕ, ∀ n,
      stableLevyCountableGridUpcrossings α p θ u hu0
        (stableLevyCountableCompactGrid u T n) L a b z ≤ K) :
    ∃ c : ℝ, Tendsto (fun i => L (stableLevyCountableFourierObservation α p θ u z i))
      (stableLevyLeftTimeFilter u t) (𝓝 c) := by
  let C := Real.exp ((T : ℝ)*|(stableLevyContinuousCharacteristicExponent α p θ).re|)
  have hev : ∀ᶠ i in stableLevyLeftTimeFilter u t, u i < t :=
    (tendsto_comap : Tendsto u (stableLevyLeftTimeFilter u t) (𝓝[Iio t] t)).eventually self_mem_nhdsWithin
  have hbound : ∀ᶠ i in stableLevyLeftTimeFilter u t,
      |L (stableLevyCountableFourierObservation α p θ u z i)| ≤ C := by
    filter_upwards [hev] with i hi
    let w := stableLevyCountableFourierObservation α p θ u z i
    have hnorm : ‖w‖ ≤ C := stableLevyCountableFourierObservation_norm_le α p θ u z i T (hi.le.trans htT)
    have hneg : -(L w) ≤ ‖w‖ := by simpa only [map_neg,norm_neg] using hL (-w)
    exact abs_le.mpr ⟨by linarith, (hL w).trans hnorm⟩
  refine tendsto_of_no_upcrossings Rat.denseRange_cast ?_
    (isBoundedUnder_of_eventually_le (hbound.mono (fun i hi => (le_abs_self _).trans hi)))
    (isBoundedUnder_of_eventually_ge (hbound.mono (fun i hi => (abs_le.mp hi).1)))
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ hab
  obtain ⟨K,hK⟩ := hcross a b (Rat.cast_lt.mp hab)
  exact stableLevy_left_fourier_no_upcrossings α p θ u hu0 z T A t hAt htT L a b hab K hK

end ProSto.Basics
