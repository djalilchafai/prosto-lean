import ProSto.Brownian.EnglishHittingTimeRawBoundary
import ProSto.Brownian.EnglishSupremumMeasurabilityCompanions

/-! Isolated D15: the actual compact supremum on an original nondegenerate
Brownian probability space need not be raw measurable. Every path is bounded
on the compact interval used, so conditional real-supremum totalization is
not responsible for the counterexample. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian.EnglishRawSup
abbrev Sample := EnglishHittingRaw.Sample
abbrev P := EnglishHittingRaw.P
abbrev F := EnglishHittingRaw.F
abbrev scalar := EnglishHittingRaw.scalar

theorem scalar_on_null (H : Set ℝ≥0) (s x : ℝ≥0) :
    scalar H s (Sum.inr x) = if x=s ∧ x∈H then 1 else 0 := rfl

theorem scalar_compact_bounded (H : Set ℝ≥0) (t : ℝ≥0) (ω : Sample) :
    BddAbove ((fun s => scalar H s ω) '' Icc (0 : ℝ≥0) t) := by
  cases ω with
  | inl w =>
    exact ((isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t)).image
      ((continuous_apply 0).comp w.continuous)).bddAbove
  | inr x =>
    refine ⟨1,?_⟩
    rintro y ⟨s,hs,rfl⟩
    change scalar H s (Sum.inr x)≤1
    rw [scalar_on_null]
    split_ifs <;> norm_num

theorem null_component_sup (H : Set ℝ≥0) (t x : ℝ≥0) :
    pathSupremum (B := scalar H) t (Sum.inr x) = if x∈H ∧ x≤t then 1 else 0 := by
  classical
  have hn : ((fun s => scalar H s (Sum.inr x)) '' Icc (0 : ℝ≥0) t).Nonempty :=
    ⟨scalar H 0 (Sum.inr x),0,⟨le_rfl,zero_le⟩,rfl⟩
  have hb := scalar_compact_bounded H t (Sum.inr x)
  by_cases hx : x∈H ∧ x≤t
  · rw [ite_eq_left hx]
    apply le_antisymm
    · apply csSup_le hn
      rintro y ⟨s,hs,rfl⟩
      change scalar H s (Sum.inr x)≤1
      rw [scalar_on_null]
      split_ifs <;> norm_num
    · apply le_csSup hb
      exact ⟨x,⟨zero_le,hx.2⟩,by simp [scalar_on_null,hx.1]⟩
  · rw [ite_eq_right hx]
    have hz (s : ℝ≥0) (hs : s∈Icc (0 : ℝ≥0) t) : scalar H s (Sum.inr x)=0 := by
      rw [scalar_on_null]
      apply ite_eq_right
      rintro ⟨hxs,hH⟩
      exact hx ⟨hH,hxs.le.trans hs.2⟩
    apply le_antisymm
    · apply csSup_le hn
      rintro y ⟨s,hs,rfl⟩
      exact (hz s hs).le
    · apply le_csSup hb
      exact ⟨0,⟨le_rfl,zero_le⟩,hz 0 ⟨le_rfl,zero_le⟩⟩

theorem exists_bounded_nonmeasurable : ∃ H : Set ℝ≥0, ∃ t : ℝ≥0,
    0<t ∧ ¬MeasurableSet H ∧ H⊆Iic t := by
  classical
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  have hex : ∃ n : ℕ, ¬MeasurableSet (H∩Iic ((n : ℝ≥0)+1)) := by
    by_contra! hh
    apply hH
    have he : H=⋃ n : ℕ, H∩Iic ((n : ℝ≥0)+1) := by
      ext x
      constructor
      · intro hx
        obtain ⟨n,hn⟩ := exists_nat_ge x
        exact mem_iUnion.mpr ⟨n,hx,hn.trans (le_add_of_nonneg_right zero_le)⟩
      · intro hx
        obtain ⟨n,hn⟩ := mem_iUnion.mp hx
        exact hn.1
    rw [he]
    exact MeasurableSet.iUnion hh
  obtain ⟨n,hn⟩ := hex
  exact ⟨H∩Iic ((n : ℝ≥0)+1),(n : ℝ≥0)+1,by positivity,hn,fun _ hx => hx.2⟩

theorem supremum_not_measurable (H : Set ℝ≥0) (t : ℝ≥0)
    (hH : ¬MeasurableSet H) (hbound : H⊆Iic t) :
    ¬Measurable (pathSupremum (B := scalar H) t) := by
  intro hm
  have hr := hm.comp (measurable_inr : Measurable (Sum.inr : ℝ≥0 → Sample))
  have he : (fun x => pathSupremum (B := scalar H) t (Sum.inr x)) ⁻¹' {1}=H := by
    ext x
    by_cases hx : x∈H
    · have hxt : x≤t := hbound hx
      simp [null_component_sup,hx,hxt]
    · simp [null_component_sup,hx]
  exact hH (he ▸ (measurableSet_singleton (1 : ℝ)).preimage hr)

theorem source_counterexample : ∃ H : Set ℝ≥0, ∃ t : ℝ≥0, 0<t ∧
    IsSourceFilteredBrownian 1 P F (RawNondegenerateBoundary.B H) ∧
    IsFrenchSourceBrownian 1 P (RawNondegenerateBoundary.B H) ∧
    (∀ ω, BddAbove ((fun s => scalar H s ω) '' Icc (0 : ℝ≥0) t)) ∧
    ¬Measurable (pathSupremum (B := scalar H) t) ∧
    AEMeasurable (pathSupremum (B := scalar H) t) P ∧
    ¬Measurable[F t] (pathSupremum (B := scalar H) t) ∧
    ¬P.IsComplete ∧ ¬BrownianCompleteFiltration P F := by
  obtain ⟨H,t,ht,hH,hbound⟩ := exists_bounded_nonmeasurable
  have hb := RawNondegenerateBoundary.B_isBrownian H
  have hnot := supremum_not_measurable H t hH hbound
  refine ⟨H,t,ht,hb,hb.isFrenchSourceBrownian,scalar_compact_bounded H t,hnot,?_,?_,
    EnglishHittingRaw.original_measure_not_complete H hH,
    EnglishHittingRaw.original_filtration_not_complete H hH⟩
  · exact source_pathSupremum_aemeasurable P (scalar H)
      (fun s => (measurable_pi_apply 0).comp ((hb.adapted s).mono (F.le s) le_rfl))
      (hb.continuous_ae.mono (fun ω hω => (continuous_apply 0).comp hω)) t
  · intro hm
    exact hnot (hm.mono (F.le t) le_rfl)
end ProSto.Brownian.EnglishRawSup
