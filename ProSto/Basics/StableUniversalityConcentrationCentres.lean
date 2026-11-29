import ProSto.Basics.StableUniversalityVanishingIntervals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Sequences

/-! Weak convergence itself bounds centres of intervals carrying fixed positive
mass. Tightness is derived from weak convergence, never supplied for a walk. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

lemma stableUniversality_weak_concentration_centres_radius
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hμ : Tendsto μ atTop (𝓝 ν)) (c r : ℕ → ℝ) {δ : ℝ} (hδ : 0<δ)
    (hm : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (c n-r n) (c n+r n))) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, |c n|≤R+r n := by
  have ht : IsTightMeasureSet (Set.range (fun n => (μ n : Measure ℝ))) :=
    isTightMeasureSet_of_tendsto_charFun (by fun_prop)
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμ)
  obtain ⟨K,hK,hKM⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (δ/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨R,hR,hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨R,hR,?_⟩
  filter_upwards [hm] with n hmn
  by_contra hbig
  have hxlarge : c n< -(R+r n) ∨ R+r n<c n := by
    by_cases hl : c n< -(R+r n)
    · exact Or.inl hl
    · exact Or.inr (lt_of_not_ge (fun hh => hbig (abs_le.mpr ⟨le_of_not_gt hl,hh⟩)))
  have hs : Icc (c n-r n) (c n+r n)⊆Kᶜ := by
    intro x hx hxK
    have hxb := hbound x hxK
    rw [Real.norm_eq_abs,abs_le] at hxb
    rcases hxlarge with hl | hh
    · linarith [hx.2,hxb.1]
    · linarith [hx.1,hxb.2]
  have hle := hmn.trans ((measure_mono hs).trans (hKM _ ⟨n,rfl⟩))
  have hh : ENNReal.ofReal (δ/2)<ENNReal.ofReal δ := ENNReal.ofReal_lt_ofReal_iff hδ |>.mpr (by linarith)
  exact not_le_of_gt hh hle

lemma stableUniversality_weak_concentration_centres
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (hμ : Tendsto μ atTop (𝓝 ν)) (c r : ℕ → ℝ) {δ : ℝ} (hδ : 0<δ)
    (hr : ∀ᶠ n in atTop, r n≤1)
    (hm : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (c n-r n) (c n+r n))) :
    ∃ R : ℝ, 0<R ∧ ∀ᶠ n in atTop, |c n|≤R := by
  obtain ⟨R,hR,hb⟩ := stableUniversality_weak_concentration_centres_radius μ ν hμ c r hδ hm
  refine ⟨R+1,by linarith,?_⟩
  filter_upwards [hr,hb] with n hn hb
  linarith

lemma stableUniversality_no_atomless_shrinking_intervals
    (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    [NullSingletonClass (ν : Measure ℝ)]
    (hμ : Tendsto μ atTop (𝓝 ν)) (c r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    {δ : ℝ} (hδ : 0<δ)
    (hm : ∀ᶠ n in atTop, ENNReal.ofReal δ≤(μ n : Measure ℝ) (Icc (c n-r n) (c n+r n))) : False := by
  obtain ⟨R,hR,hbound⟩ := stableUniversality_weak_concentration_centres μ ν hμ c r hδ
    (hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ)<1))) hm
  have hmem : ∃ᶠ n in atTop, c n∈Icc (-R) R :=
    (hbound.mono (fun n hn => abs_le.mp hn)).frequently
  obtain ⟨a,ha,φ,hφ,hca⟩ := isCompact_Icc.tendsto_subseq' hmem
  exact stableUniversality_no_converging_concentration (fun n => μ (φ n)) ν
    (hμ.comp hφ.tendsto_atTop) (c ∘ φ) (r ∘ φ) a hca (hr.comp hφ.tendsto_atTop) hδ
    (hφ.tendsto_atTop.eventually hm)

end ProSto.Basics
