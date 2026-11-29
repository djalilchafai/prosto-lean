import ProSto.Brownian.WienerIntegralDoobCountable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The source continuous Doob estimate is derived from finite grids,
countable monotone convergence and continuity on each compact interval. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def sourceWienerCompactClip (T : ℝ≥0) (x : ℝ) : Icc (0 : ℝ≥0) T :=
  ⟨min T x.toNNReal,⟨by positivity,min_le_left _ _⟩⟩

theorem sourceWienerCompactClip_continuous (T : ℝ≥0) : Continuous (sourceWienerCompactClip T) := by
  exact Continuous.subtype_mk (by fun_prop) _

theorem sourceWienerCompactClip_eq (T : ℝ≥0) (t : Icc (0 : ℝ≥0) T) :
    sourceWienerCompactClip T (t : ℝ≥0) = t := by
  apply Subtype.ext
  simp only [sourceWienerCompactClip,Real.toNNReal_coe,min_eq_right t.prop.2]

theorem sourceWienerCompact_norm_sq_dense (T : ℝ≥0) (f : C(Icc (0 : ℝ≥0) T,ℝ)) :
    ENNReal.ofReal (‖f‖^2) = ⨆ q : ℚ,ENNReal.ofReal ((f (sourceWienerCompactClip T q))^2) := by
  letI : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0,⟨le_rfl,by positivity⟩⟩⟩
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((f (sourceWienerCompactClip T x))^2)
  have hc : Continuous F := ENNReal.continuous_ofReal.comp
    ((f.continuous.comp (sourceWienerCompactClip_continuous T)).pow 2)
  have hd : Dense (Set.range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast
  have hs : (⨆ q : ℚ,F q) = ⨆ x : ℝ,F x := by
    rw [← iSup_range']
    exact hd.ciSup' hc
  apply le_antisymm
  · obtain ⟨t,ht,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set (Icc (0 : ℝ≥0) T)).Nonempty)
      (f.continuous.norm.continuousOn)
    have hn : ‖f‖ = ‖f t‖ := le_antisymm
      ((ContinuousMap.norm_le f (norm_nonneg _) ).mpr (fun u => hmax (mem_univ u)))
      (f.norm_coe_le_norm t)
    rw [hn,Real.norm_eq_abs,sq_abs]
    have he : F (t : ℝ≥0) = ENNReal.ofReal ((f t)^2) := by dsimp [F];rw [sourceWienerCompactClip_eq]
    rw [← he]
    change F (t : ℝ≥0) ≤ ⨆ q : ℚ,F q
    rw [hs]
    exact le_iSup F (t : ℝ≥0)
  · apply iSup_le
    intro q
    apply ENNReal.ofReal_le_ofReal
    have h := f.norm_coe_le_norm (sourceWienerCompactClip T q)
    have hh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg f)).mpr h
    simpa only [Real.norm_eq_abs,sq_abs] using hh

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M ℱ P)

include hM in
theorem sourceWiener_continuous_doob (T : ℝ≥0)
    (X : Ω → C(Icc (0 : ℝ≥0) T,ℝ))
    (he : ∀ t : Icc (0 : ℝ≥0) T,(fun ω => X ω t) =ᵐ[P] M t)
    (h2 : ∀ t,MemLp (M t) 2 P) :
    ∫⁻ ω,ENNReal.ofReal (‖X ω‖^2) ∂P ≤ ENNReal.ofReal (4 * ∫ ω,(M T ω)^2 ∂P) := by
  have ha := ae_all_iff.mpr (fun q : ℚ => he (sourceWienerCompactClip T q))
  calc
    _ = ∫⁻ ω,⨆ q : ℚ,ENNReal.ofReal ((M (sourceWienerCompactClip T q) ω)^2) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ha] with ω hω
      rw [sourceWienerCompact_norm_sq_dense]
      simp only [hω]
    _ ≤ _ := sourceWiener_countable_time_doob P ℱ M hM T
      (fun q : ℚ => (sourceWienerCompactClip T q : ℝ≥0)) (fun q => (sourceWienerCompactClip T q).prop.2) h2

end ProSto.Brownian
