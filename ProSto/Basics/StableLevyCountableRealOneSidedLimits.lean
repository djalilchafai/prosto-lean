import ProSto.Basics.StableLevyCountablePhaseLimits
import ProSto.Basics.StableLevyPhaseRecoverRealLimit
import ProSto.Basics.StableLevyCountableLocallyBounded
import ProSto.Basics.StableLevyCountableVersionConsistency

/-! Actual finite real left and right limits at every real time on one
probability-one event. Local boundedness and rational Fourier limits are
both derived from the original constructed stable finite-dimensional laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_countable_real_one_sided_limits_ae (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : ℕ → ℝ≥0) (hu0 : u 0 = 0) :
    ∀ᵐ z ∂(stableLevyCountableProcessLaw α p hα hα2 hp0 hp1 u : Measure (ℕ → ℝ)),
      ∀ t : ℝ≥0,
        (∃ c : ℝ, Tendsto z (stableLevyRightTimeFilter u t) (𝓝 c)) ∧
        (∃ c : ℝ, Tendsto z (stableLevyLeftTimeFilter u t) (𝓝 c)) := by
  filter_upwards [stableLevy_countable_phase_one_sided_limits_ae α p hα hα2 hp0 hp1 u hu0,
    stableLevy_countable_locally_bounded_ae α p hα hα2 hp0 hp1 u,
    stableLevy_countable_equal_times_ae α p hα hα2 hp0 hp1 u] with z hphase hbounded hconsistent
  intro t
  obtain ⟨T,hT⟩ := exists_nat_gt ((t : ℝ)+1)
  have htT : t < (T : ℝ≥0) := by
    have hh : (t : ℝ) < (T : ℝ) := by linarith
    exact_mod_cast hh
  obtain ⟨B,hB⟩ := hbounded T
  obtain ⟨θ,hθ,hsmall⟩ := stableLevy_small_positive_rational_phase B
  have hrep (i : ℕ) : u (stableLevyCountableCoordinateRepresentative u i) = u i :=
    stableLevyCountableTimeRepresentative_time u _
  have he : (fun i => z (stableLevyCountableCoordinateRepresentative u i)) = z := by
    funext i
    exact (hconsistent i _ (hrep i).symm).symm
  have hbr : ∀ᶠ i in stableLevyRightTimeFilter u t,
      |z (stableLevyCountableCoordinateRepresentative u i)| ≤ B := by
    have hev := ((tendsto_comap : Tendsto u (stableLevyRightTimeFilter u t) (𝓝[Ioi t] t)).mono_right
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds htT)
    filter_upwards [hev] with i hi
    exact hB _ (by rw [hrep];exact hi.le)
  have hbl : ∀ᶠ i in stableLevyLeftTimeFilter u t,
      |z (stableLevyCountableCoordinateRepresentative u i)| ≤ B := by
    have hev := ((tendsto_comap : Tendsto u (stableLevyLeftTimeFilter u t) (𝓝[Iio t] t)).mono_right
      nhdsWithin_le_nhds).eventually (Iio_mem_nhds htT)
    filter_upwards [hev] with i hi
    exact hB _ (by rw [hrep];exact hi.le)
  obtain ⟨⟨cr,hr⟩,⟨cl,hl⟩⟩ := hphase θ t
  have hright := stableLevy_real_limit_of_phase _ (fun i => z (stableLevyCountableCoordinateRepresentative u i))
    B θ hθ hsmall hbr cr hr
  have hleft := stableLevy_real_limit_of_phase _ (fun i => z (stableLevyCountableCoordinateRepresentative u i))
    B θ hθ hsmall hbl cl hl
  rw [he] at hright hleft
  exact ⟨⟨_,hright⟩,⟨_,hleft⟩⟩

end ProSto.Basics
