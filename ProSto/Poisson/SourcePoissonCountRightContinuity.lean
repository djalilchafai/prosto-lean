import ProSto.Poisson.SourcePoissonResidualPath
import ProSto.Poisson.SourcePoissonClockNonexplosion

/-! Source `strong:markov:pp`: actual count paths are constant up to the
next arrival and hence right-continuous, including at jump times. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonCount_right_cell (w : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (u : ℝ) (htu : t ≤ u)
    (hunext : u < sourcePoissonArrival w (sourcePoissonCount w t+1)) :
    sourcePoissonCount w u = sourcePoissonCount w t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t ht hp hu _).mp rfl
  exact (sourcePoissonCount_eq_iff_bracket w u (ht.trans htu) hp hu _).mpr
    ⟨hb.1.trans htu, hunext⟩

theorem sourcePoissonPath_rightContinuous (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ≥0) :
    ContinuousWithinAt (sourcePoissonPath w) (Ici t) t := by
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t,
      (u : ℝ) < sourcePoissonArrival w (sourcePoissonCount w t+1) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hb.2)
  have he : (fun _ : ℝ≥0 => sourcePoissonPath w t) =ᶠ[𝓝[Ici t] t] sourcePoissonPath w := by
    filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu' htu
    exact (sourcePoissonCount_right_cell w t t.prop hp hu u (by exact_mod_cast htu) hu').symm
  exact tendsto_const_nhds.congr' he

theorem sourcePoisson_iid_rightContinuous_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (sourcePoissonPath (fun k => E k ω)) (Ici t) t := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
  exact sourcePoissonPath_rightContinuous _ hω.1 hω.2

end ProSto.Poisson
