import ProSto.Brownian.ItoSourceExpectedEnergy
import ProSto.Martingales.LpBoundedSourceDominatedConvergence

/-! Actual bounded value truncations of source integrands, with adaptation,
càdlàg paths and mean-square approximation derived from the original
hypotheses. This supplies bounded approximation, not time-step density. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

def itoSourceClip (a : ℝ≥0) (x : ℝ) : ℝ := max (-(a : ℝ)) (min (a : ℝ) x)

lemma itoSourceClip_continuous (a : ℝ≥0) : Continuous (itoSourceClip a) :=
  continuous_const.max (continuous_const.min continuous_id)

lemma itoSourceClip_abs_le (a : ℝ≥0) (x : ℝ) : |itoSourceClip a x| ≤ (a : ℝ) := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith [a.coe_nonneg]) (min_le_left _ _)⟩

lemma itoSourceClip_abs_le_self (a : ℝ≥0) (x : ℝ) : |itoSourceClip a x| ≤ |x| := by
  apply abs_le.mpr
  constructor
  · apply (le_min (show -|x| ≤ (a : ℝ) from (neg_nonpos.mpr (abs_nonneg _)).trans a.coe_nonneg)
      (neg_abs_le x)).trans (le_max_right _ _)
  · exact max_le ((neg_nonpos.mpr a.coe_nonneg).trans (abs_nonneg x))
      ((min_le_right _ _).trans (le_abs_self x))

lemma itoSourceClip_eq_self (a : ℝ≥0) (x : ℝ) (hx : |x| ≤ (a : ℝ)) : itoSourceClip a x = x := by
  simp only [itoSourceClip, min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]

lemma itoSourceClip_tendsto (x : ℝ) :
    Tendsto (fun n : ℕ => itoSourceClip (n : ℝ≥0) x) atTop (𝓝 x) := by
  obtain ⟨N,hN⟩ := exists_nat_ge |x|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (itoSourceClip_eq_self (n : ℝ≥0) x (hN.trans (by exact_mod_cast hn))).symm

/-- Genuine bounded truncations converge in L2 for every actual L2
function. No convergence or approximation premise is supplied. -/
theorem itoSourceClip_L2_tendsto {A : Type*} [MeasurableSpace A] {μ : Measure A}
    (f : A → ℝ) (hf : MemLp f 2 μ) :
    Tendsto (fun n : ℕ => eLpNorm ((fun x => itoSourceClip (n : ℝ≥0) (f x)) - f) 2 μ) atTop (𝓝 0) := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hs : MemLp (fun x => |f x|) (ENNReal.ofReal 2) μ := by
    simpa only [Real.norm_eq_abs] using hf'.norm
  have h := ProSto.Martingales.lpSource_dominated_moments_and_Lp
    (fun n x => itoSourceClip (n : ℝ≥0) (f x))
    (fun n => (itoSourceClip_continuous _).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    f (fun x => |f x|) 2 (by norm_num) hf' hs (fun _ => abs_nonneg _)
    (Filter.Eventually.of_forall (fun x n => itoSourceClip_abs_le_self _ _))
    (Filter.Eventually.of_forall (fun x => itoSourceClip_tendsto (f x)))
  simpa using h.2

def itoSourceClippedProcess {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (a : ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℝ := itoSourceClip a (H t ω)

lemma itoSourceClippedProcess_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (a : ℝ≥0) :
    Adapted F (itoSourceClippedProcess H a) :=
  fun t => (itoSourceClip_continuous a).measurable.comp (hH t)

lemma itoSourceClippedProcess_cadlag_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (a : ℝ≥0) :
    ∀ᵐ ω ∂P, IsCadlag (fun t => itoSourceClippedProcess H a t ω) := by
  filter_upwards [hc] with ω hω
  exact hω.continuous_comp (itoSourceClip_continuous a)

/-- Every bounded value truncation is genuinely L2 on every finite horizon,
without an expected-energy hypothesis on the original integrand. -/
theorem itoSourceClippedProcess_memLp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (a T : ℝ≥0) :
    MemLp (fun p : ℝ × Ω => itoSourceClippedProcess H a (Real.toNNReal p.1) p.2) 2
      (itoSourceTimeProbability P T) := by
  have hm := itoSourceTimeProbability_aemeasurable P H (fun t => (hH t).mono (F.le t) le_rfl) hc T
  apply MemLp.of_bound ((itoSourceClip_continuous a).comp_aestronglyMeasurable hm.aestronglyMeasurable) a
  exact Filter.Eventually.of_forall (fun p => itoSourceClip_abs_le a (H (Real.toNNReal p.1) p.2))

/-- Derived L2 approximation in the explicit finite-expected-energy class. -/
theorem itoSourceClippedProcess_L2_approximation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    Tendsto (fun n : ℕ => eLpNorm
      ((fun p : ℝ × Ω => itoSourceClippedProcess H (n : ℝ≥0) (Real.toNNReal p.1) p.2) -
       (fun p => H (Real.toNNReal p.1) p.2)) 2 (itoSourceTimeProbability P T)) atTop (𝓝 0) :=
  itoSourceClip_L2_tendsto _ ((itoSourceExpectedEnergy_iff_memLp P H
    (fun t => (hH t).mono (F.le t) le_rfl) hc T).mp hE)

end
end ProSto.Brownian
