import ProSto.Brownian.QuadraticVariationFrenchGrowthDefinition
import Mathlib.Analysis.Asymptotics.Defs

/-! The local growth representation is exactly the usual right-at-zero big-O
condition together with local finiteness of its ordinary fourth moments.
No global-time bound, fixed exponent a=1, or path continuity is added. -/
open MeasureTheory ProbabilityTheory Set Filter Asymptotics
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem frenchQvFourthMomentGrowth_iff_bigO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : FrenchQvFourthMomentGrowth P X ↔
    ∃ a : ℝ,0 < a ∧
      (∀ᶠ h : ℝ≥0 in 𝓝[>] 0,MemLp (fun ω => X h ω-X 0 ω) 4 P) ∧
      (fun h : ℝ≥0 => ∫ ω,|X h ω-X 0 ω|^4 ∂P) =O[𝓝[>] 0]
        (fun h : ℝ≥0 => (h:ℝ)^(1+a)) := by
  constructor
  · rintro ⟨a,ha,C,hC,ε,hε,hg⟩
    have he : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,(h:ℝ) < ε :=
      (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hε)
    have hs : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,0 < h := self_mem_nhdsWithin
    refine ⟨a,ha,?_,?_⟩
    · exact (he.and hs).mono (fun h hh => (hg h hh.2 hh.1.le).1)
    · apply isBigO_iff.mpr
      refine ⟨C,?_⟩
      filter_upwards [he,hs] with h he hs
      have hn : 0 ≤ ∫ ω,|X h ω-X 0 ω|^4 ∂P :=
        integral_nonneg (fun ω => pow_nonneg (abs_nonneg (X h ω-X 0 ω)) 4)
      have hp : 0 ≤ (h:ℝ)^(1+a) := Real.rpow_nonneg h.property (1+a)
      change |∫ ω,|X h ω-X 0 ω|^4 ∂P| ≤ C*|(h:ℝ)^(1+a)|
      rw [abs_of_nonneg hn,abs_of_nonneg hp]
      exact (hg h hs he.le).2
  · rintro ⟨a,ha,hMem,hO⟩
    obtain ⟨C,hC⟩ := isBigO_iff.mp hO
    have he : ∀ᶠ h : ℝ≥0 in 𝓝[>] 0,MemLp (fun ω => X h ω-X 0 ω) 4 P ∧
        (∫ ω,|X h ω-X 0 ω|^4 ∂P) ≤ max C 0*(h:ℝ)^(1+a) := by
      filter_upwards [hMem,hC] with h hm hc
      refine ⟨hm,?_⟩
      have hn : 0 ≤ ∫ ω,|X h ω-X 0 ω|^4 ∂P := integral_nonneg (fun ω => pow_nonneg (abs_nonneg _) _)
      have hp : 0 ≤ (h:ℝ)^(1+a) := Real.rpow_nonneg h.property (1+a)
      change |∫ ω,|X h ω-X 0 ω|^4 ∂P| ≤ C*|(h:ℝ)^(1+a)| at hc
      rw [abs_of_nonneg hn,abs_of_nonneg hp] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg h.property _))
    obtain ⟨r,hr,hball⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).mp he
    refine ⟨a,ha,max C 0,le_max_right _ _,r/2,by positivity,?_⟩
    intro h hh hhr
    apply hball
    constructor
    · change dist h 0 < r
      have hl : (h:ℝ) < r := by linarith
      simpa [NNReal.dist_eq] using hl
    · exact hh

theorem frenchQvFourthMomentGrowth_iff_ordinary_bigO {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (hm : ∀ t,Measurable (X t)) :
    FrenchQvFourthMomentGrowth P X ↔
    ∃ a : ℝ,0 < a ∧
      (∀ᶠ h : ℝ≥0 in 𝓝[>] 0,Integrable (fun ω => |X h ω-X 0 ω|^4) P) ∧
      (fun h : ℝ≥0 => ∫ ω,|X h ω-X 0 ω|^4 ∂P) =O[𝓝[>] 0]
        (fun h : ℝ≥0 => (h:ℝ)^(1+a)) := by
  rw [frenchQvFourthMomentGrowth_iff_bigO]
  have he (h : ℝ≥0) : MemLp (fun ω => X h ω-X 0 ω) 4 P ↔
      Integrable (fun ω => |X h ω-X 0 ω|^4) P :=
    qv_memLp_four_iff_fourth_integrable (show AEStronglyMeasurable (fun ω => X h ω-X 0 ω) P from
      ((hm h).sub (hm 0)).aestronglyMeasurable)
  constructor
  · rintro ⟨a,ha,hmem,hO⟩
    exact ⟨a,ha,hmem.mono (fun h hh => (he h).mp hh),hO⟩
  · rintro ⟨a,ha,hmem,hO⟩
    exact ⟨a,ha,hmem.mono (fun h hh => (he h).mpr hh),hO⟩

end ProSto.Brownian
