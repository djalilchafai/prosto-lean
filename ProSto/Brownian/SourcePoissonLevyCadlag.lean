import ProSto.Poisson.PpsCharacterizationCountingIndependence
import ProSto.Poisson.PpsCharacterizationCountingIncrementLaw
import ProSto.Poisson.SourcePoissonCountRightContinuity
import Mathlib.Topology.Order.Cadlag

/-! The exponential waiting-time count has independent stationary Poisson
increments. Its paths are constant on the successive arrival cells and càdlàg. -/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem poisson_count_isCadlag (w : ℕ → ℝ) (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) : IsCadlag (sourcePoissonPath w) where
  isRightContinuous t := (sourcePoissonPath_rightContinuous w hw hu t).mono Ioi_subset_Ici_self
  tendsto_nhdsLT t := by
    let n := sourcePoissonCount w t
    have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu n).mp rfl
    have cell (k : ℕ) (hk : sourcePoissonArrival w k < (t : ℝ))
        (hk' : (t : ℝ) ≤ sourcePoissonArrival w (k+1)) :
        Tendsto (sourcePoissonPath w) (𝓝[Iio t] t) (𝓝 k) := by
      have hnear : ∀ᶠ u : ℝ≥0 in 𝓝 t, sourcePoissonArrival w k < (u : ℝ) :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hk)
      apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds hnear,self_mem_nhdsWithin] with u hu' hut
      exact ((sourcePoissonCount_eq_iff_bracket w u u.prop hw hu k).mpr
        ⟨hu'.le,lt_of_lt_of_le (show (u : ℝ) < (t : ℝ) from hut) hk'⟩).symm
    by_cases ht : sourcePoissonArrival w n < (t : ℝ)
    · exact ⟨n,cell n ht hb.2.le⟩
    · have he := le_antisymm (not_lt.mp ht) hb.1
      cases hn : n with
      | zero =>
        have hz : t=0 := Subtype.ext (by simpa [hn,sourcePoissonArrival] using he)
        subst t
        exact ⟨0,by simp⟩
      | succ k =>
        have hprev := sourcePoissonArrival_strictMono w hw (Nat.lt_succ_self k)
        rw [hn] at he
        exact ⟨k,cell k (hprev.trans_eq he.symm) he.le⟩

theorem source_poisson_levy_piecewise_cadlag {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : ℕ → Ω → ℝ)
    (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ (n : ℕ) (u : Fin (n+1) → ℝ≥0), Monotone u →
      HasLaw (fun ω (i : Fin n) => sourcePoissonIidPath E ω (u i.succ) -
        sourcePoissonIidPath E ω (u i.castSucc))
        (Measure.pi fun i : Fin n => poissonMeasure
          (Real.toNNReal (rate * ((u i.succ : ℝ) - (u i.castSucc : ℝ))))) P) ∧
    ∀ᵐ ω ∂P, let A := sourcePoissonArrival (fun i => E i ω)
      StrictMono A ∧ (∀ x : ℝ, ∃ n, x < A n) ∧
      (∀ (n : ℕ) (t : ℝ≥0), sourcePoissonIidPath E ω t=n ↔ A n ≤ t ∧ (t : ℝ) < A (n+1)) ∧
      IsCadlag (sourcePoissonIidPath E ω) := by
  refine ⟨fun n u hu => (pps_counting_increment_families_independent P E hE rate hr hlaw hind n u hu).hasLaw_pi
    (fun i => pps_counting_increment_poisson_law P E hE rate hr hlaw hind _ _ (hu (Fin.castSucc_le_succ i))),?_⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hω
  exact ⟨sourcePoissonArrival_strictMono _ hω.1,hω.2,fun n t =>
    sourcePoissonCount_eq_iff_bracket _ t t.prop hω.1 hω.2 n,poisson_count_isCadlag _ hω.1 hω.2⟩

end ProSto.Brownian
