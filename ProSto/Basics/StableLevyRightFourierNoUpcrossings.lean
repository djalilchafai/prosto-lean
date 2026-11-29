import ProSto.Basics.StableLevyRightFourierOscillationExcluded

/-! The filter formulation of the proved right-hand no-oscillation
condition on actual countable-time Fourier observations. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyRightTimeFilter (u : ℕ → ℝ≥0) (t : ℝ≥0) : Filter ℕ :=
  Filter.comap u (𝓝[Ioi t] t)

theorem stableLevy_right_fourier_no_upcrossings (α p θ : ℝ)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) (z : ℕ → ℝ) (T t B : ℝ≥0)
    (htB : t < B) (hBT : B ≤ T) (L : ℂ →L[ℝ] ℝ) (a b : ℝ) (hab : a < b) (K : ℕ)
    (hK : ∀ n, stableLevyCountableGridUpcrossings α p θ u hu0
      (stableLevyCountableCompactGrid u T n) L a b z ≤ K) :
    ¬((∃ᶠ i in stableLevyRightTimeFilter u t, L (stableLevyCountableFourierObservation α p θ u z i) < a) ∧
      ∃ᶠ i in stableLevyRightTimeFilter u t, b < L (stableLevyCountableFourierObservation α p θ u z i)) := by
  rintro ⟨hlo,hhi⟩
  apply stableLevy_right_fourier_oscillation_excluded α p θ u hu0 z T t B htB hBT L a b hab K hK
  · intro c htc hcB
    have hevent : ∀ᶠ i in stableLevyRightTimeFilter u t, t < u i ∧ u i < c :=
      (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).eventually
        (Ioo_mem_nhdsGT htc)
    rcases (hlo.and_eventually hevent).exists with ⟨i,hi,hui⟩
    exact ⟨i,hui.1,hui.2,hi.le⟩
  · intro c htc hcB
    have hevent : ∀ᶠ i in stableLevyRightTimeFilter u t, t < u i ∧ u i < c :=
      (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).eventually
        (Ioo_mem_nhdsGT htc)
    rcases (hhi.and_eventually hevent).exists with ⟨i,hi,hui⟩
    exact ⟨i,hui.1,hui.2,hi.le⟩

end ProSto.Basics
