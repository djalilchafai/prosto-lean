import ProSto.Brownian.BrownianCompletedLevelHitting

/-! Isolated D12 deterministic source identities, including t=0. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def sourceRationalInterval (t : ℝ≥0) : Set ℝ≥0 :=
  {s | s≤t ∧ ∃ q : ℚ, (s : ℝ)=q}

def sourceRationalPathSup {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sSup ((fun s => B s ω) '' sourceRationalInterval t)

def sourceRationalPathInf {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -sourceRationalPathSup (fun s ω => -B s ω) t ω

theorem sourceRationalPathSup_eq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => B s ω)) :
    sourceRationalPathSup B t ω=pathSupremum (B := B) t ω := by
  have hsub : sourceRationalInterval t ⊆ Icc (0 : ℝ≥0) t := fun s hs => ⟨zero_le,hs.1⟩
  have hn : ((fun s => B s ω) '' sourceRationalInterval t).Nonempty :=
    ⟨B 0 ω,0,⟨zero_le,⟨0,by simp⟩⟩,rfl⟩
  have hb : BddAbove ((fun s => B s ω) '' Icc (0 : ℝ≥0) t) :=
    (isCompact_Icc.image hc).bddAbove
  have hbr := hb.mono (Set.image_mono hsub)
  apply le_antisymm
  · exact csSup_le hn (fun y hy => le_csSup hb (Set.image_mono hsub hy))
  · by_cases ht : t=0
    · subst t
      have he : sourceRationalInterval 0={0} := by
        ext s
        constructor
        · exact fun hs => Set.mem_singleton_iff.mpr (le_antisymm hs.1 zero_le)
        · intro hs
          subst s
          exact ⟨le_rfl,0,by simp⟩
      simp [sourceRationalPathSup,pathSupremum,he]
    · by_contra hh
      have hlt : sourceRationalPathSup B t ω<pathSupremum (B := B) t ω := lt_of_not_ge hh
      obtain ⟨q,hq0,hqt,hq⟩ := (mem_bmpropRationalSupLevelEvent_iff t _ ω).mp
        ((pathSupremum_gt_iff_rational t (lt_of_le_of_ne zero_le (Ne.symm ht)) _ ω hc).mp hlt)
      have hm : B (Real.toNNReal q) ω ∈ (fun s => B s ω) '' sourceRationalInterval t :=
        ⟨_,⟨hqt,⟨q,Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq0)⟩⟩,rfl⟩
      exact (not_lt_of_ge (le_csSup hbr hm)) hq

theorem sourceRationalPathInf_eq {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => B s ω)) :
    sourceRationalPathInf B t ω=pathInfimum (B := B) t ω := by
  rw [sourceRationalPathInf,sourceRationalPathSup_eq _ _ _ hc.neg,
    pathSupremum_neg_eq_neg_pathInfimum,neg_neg]

theorem source_hit_iff_rational_extrema {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (t : ℝ≥0) (ω : Ω) (hc : Continuous (fun s => B s ω)) :
    brownianLevelHittingTime B a ω≤t ↔
      sourceRationalPathInf B t ω≤a ∧ a≤ sourceRationalPathSup B t ω := by
  rw [sourceRationalPathInf_eq B t ω hc,sourceRationalPathSup_eq B t ω hc]
  exact brownianLevelHittingTime_le_iff_inf_sup B a ω t hc

theorem source_hit_nonnegative_iff_rational_sup {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ha : 0≤a) (t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => B s ω)) (h0 : B 0 ω=0) :
    brownianLevelHittingTime B a ω≤t ↔ a≤ sourceRationalPathSup B t ω := by
  rw [source_hit_iff_rational_extrema B a t ω hc]
  have hb := ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image hc).bddBelow
  have hlo : sourceRationalPathInf B t ω≤0 := by
    rw [sourceRationalPathInf_eq B t ω hc]
    exact csInf_le hb ⟨0,⟨le_rfl,zero_le⟩,h0⟩
  simp only [hlo.trans ha,true_and]

theorem source_hit_nonpositive_iff_rational_inf {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ) (ha : a≤0) (t : ℝ≥0) (ω : Ω)
    (hc : Continuous (fun s => B s ω)) (h0 : B 0 ω=0) :
    brownianLevelHittingTime B a ω≤t ↔ sourceRationalPathInf B t ω≤a := by
  rw [source_hit_iff_rational_extrema B a t ω hc]
  have hb := ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image hc).bddAbove
  have hhi : 0≤ sourceRationalPathSup B t ω := by
    rw [sourceRationalPathSup_eq B t ω hc]
    exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,h0⟩
  simp only [ha.trans hhi,and_true]
end ProSto.Brownian
