import ProSto.Brownian.BrownianLevelHittingTime
import ProSto.Brownian.BrownianCompletedPathSupremum

/-! The actual first hit is a stopping time under the explicitly printed
completion convention, with all levels and t=0 retained. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma brownianLevelHittingTime_le_iff_inf_sup {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) (t : ℝ≥0)
    (hc : Continuous (fun s => B s ω)) :
    brownianLevelHittingTime B a ω ≤ t ↔
      pathInfimum (B := B) t ω ≤ a ∧ a ≤ pathSupremum (B := B) t ω := by
  rw [brownianLevelHittingTime_le_iff B a ω t hc]
  have hne : ((fun s => B s ω) '' Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨B 0 ω, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hcompact : IsCompact ((fun s => B s ω) '' Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.image hc
  constructor
  · rintro ⟨s, hs, hh⟩
    have hm : a ∈ (fun s => B s ω) '' Icc (0 : ℝ≥0) t :=
      ⟨s, ⟨zero_le, hs⟩, hh⟩
    exact ⟨csInf_le hcompact.bddBelow hm, le_csSup hcompact.bddAbove hm⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨s, hs, hse⟩ := hcompact.sInf_mem hne
    obtain ⟨u, hu, hue⟩ := hcompact.sSup_mem hne
    have hbetween : a ∈ uIcc (B s ω) (B u ω) := by
      change min (B s ω) (B u ω) ≤ a ∧ a ≤ max (B s ω) (B u ω)
      exact ⟨(min_le_left _ _).trans (hse.trans_le hlo),
        (hhi.trans hue.symm.le).trans (le_max_right _ _)⟩
    obtain ⟨r, hr, hre⟩ := intermediate_value_uIcc hc.continuousOn hbetween
    refine ⟨r, ?_, hre⟩
    exact (show r ≤ max s u from hr.2).trans (max_le hs.2 hu.2)

/-- The actual infimum inherits adaptation from the supremum of `-B`. -/
theorem brownian_pathInfimum_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (t : ℝ≥0) :
    Measurable[F t] (pathInfimum (B := B) t) := by
  have hn := brownian_pathSupremum_adapted P F hcomplete (fun s ω => -B s ω)
    (fun s => (hm s).neg) (hc.mono fun ω hω => hω.neg) t
  have he : pathInfimum (B := B) t =
      fun ω => -pathSupremum (B := fun s ω => -B s ω) t ω := by
    funext ω
    rw [pathSupremum_neg_eq_neg_pathInfimum, neg_neg]
  rw [he]
  exact hn.neg

/-- No target stopping contract is assumed: continuity identifies the actual
hit event with measurable extrema, and F₀ null sets handle its exceptional paths. -/
theorem brownianLevelHittingTime_isStoppingTime {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (a : ℝ) :
    IsStoppingTime F (brownianLevelHittingTime B a) := by
  intro t
  apply brownian_completed_event_of_ae P F hcomplete t
    (E := {ω | pathInfimum (B := B) t ω ≤ a ∧ a ≤ pathSupremum (B := B) t ω})
  · have hmin := brownian_pathInfimum_adapted P F hcomplete B hm hc t
    have hmax := brownian_pathSupremum_adapted P F hcomplete B hm hc t
    let : MeasurableSpace Ω := F t
    exact (measurableSet_le hmin measurable_const).inter
      (measurableSet_le measurable_const hmax)
  · filter_upwards [hc] with ω hω
    exact propext (brownianLevelHittingTime_le_iff_inf_sup B a ω t hω)

theorem brownianLevelHittingTime_measurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) (a : ℝ) :
    Measurable (brownianLevelHittingTime B a) :=
  (brownianLevelHittingTime_isStoppingTime P F hcomplete B hm hc a).measurable'
end ProSto.Brownian
