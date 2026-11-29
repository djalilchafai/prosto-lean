import ProSto.Brownian.HittingLawRemarksDensityDerivative

/-! Unimodality and the unique mode of the actual printed nonzero-level
hitting density, including support/time-zero boundaries. -/
open MeasureTheory ProbabilityTheory Set
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem brownianLevyDensityReal_pos (a t : ℝ) (ha : a≠0) (ht : 0<t) :
    0 < brownianLevyDensityReal a t := by
  simp only [brownianLevyDensityReal,ite_eq_left ht]
  exact mul_pos (div_pos (abs_pos.mpr ha) (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

theorem brownianLevyDensityReal_strictMono_before_mode (a : ℝ) (ha : a≠0) :
    StrictMonoOn (brownianLevyDensityReal a) (Ioc 0 (a^2/3)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro t ht
    exact (brownianLevyDensityReal_hasDerivAt a t ht.1).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioc] at ht
    have htpos : 0<t := ht.1
    rw [(brownianLevyDensityReal_hasDerivAt a t ht.1).deriv]
    apply div_pos
    · exact mul_pos (brownianLevyDensityReal_pos a t ha ht.1) (by linarith [ht.2])
    · positivity

theorem brownianLevyDensityReal_strictAnti_after_mode (a : ℝ) (ha : a≠0) :
    StrictAntiOn (brownianLevyDensityReal a) (Ici (a^2/3)) := by
  have hm : 0<a^2/3 := by positivity
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro t ht
    exact (brownianLevyDensityReal_hasDerivAt a t (hm.trans_le ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    change a^2/3<t at ht
    have htpos : 0<t := hm.trans ht
    rw [(brownianLevyDensityReal_hasDerivAt a t htpos).deriv]
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg (brownianLevyDensityReal_pos a t ha htpos) (by linarith)
    · positivity

theorem brownianLevyDensityReal_unique_mode (a : ℝ) (ha : a≠0) :
    ∀ t : ℝ, t≠a^2/3 → brownianLevyDensityReal a t < brownianLevyDensityReal a (a^2/3) := by
  intro t ht
  have hm : 0<a^2/3 := by positivity
  by_cases hp : 0<t
  · rcases lt_or_gt_of_ne ht with hl | hr
    · exact brownianLevyDensityReal_strictMono_before_mode a ha ⟨hp,hl.le⟩ ⟨hm,le_rfl⟩ hl
    · exact brownianLevyDensityReal_strictAnti_after_mode a ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr.le) hr
  · simpa only [brownianLevyDensityReal,ite_eq_right hp] using
      brownianLevyDensityReal_pos a (a^2/3) ha hm

theorem brownianLevyDensityReal_zero_level (t : ℝ) : brownianLevyDensityReal 0 t=0 := by
  simp [brownianLevyDensityReal]

end ProSto.Brownian
