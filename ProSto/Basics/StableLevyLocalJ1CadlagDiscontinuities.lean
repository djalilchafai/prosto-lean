import ProSto.Basics.StableLevyFiniteStepCadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Actual cadlag paths on the compact unit interval have countably
many discontinuities. Finite-cut uniform approximations derive this
fact, which also proves Borel measurability of every actual path. This
is a topology prerequisite, not half-line trajectory convergence. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteCutFloor_eventually_constant (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (t : StableLevyJ1Time) (ht : t ∉ K) :
    ∀ᶠ x in 𝓝 t,stableLevyFiniteCutFloor K h0 x = stableLevyFiniteCutFloor K h0 t := by
  have hnear : ∀ᶠ x in 𝓝 t,∀ c ∈ K,c ≤ x ↔ c ≤ t := by
    apply K.eventually_all.mpr
    intro c hc
    by_cases hct : c < t
    · filter_upwards [eventually_gt_nhds hct] with x hx
      simp only [hx.le,hct.le]
    · have hne : c ≠ t := fun he => ht (he ▸ hc)
      have htc : t < c := lt_of_le_of_ne (le_of_not_gt hct) hne.symm
      filter_upwards [eventually_lt_nhds htc] with x hx
      simp only [not_le.mpr hx,not_le.mpr htc]
  filter_upwards [hnear] with x hx
  apply le_antisymm
  · have hh := stableLevyFiniteCutFloor_mem K h0 x
    exact stableLevyFiniteCutFloor_greatest K h0 t _ hh.1 ((hx _ hh.1).mp hh.2)
  · have hh := stableLevyFiniteCutFloor_mem K h0 t
    exact stableLevyFiniteCutFloor_greatest K h0 x _ hh.1 ((hx _ hh.1).mpr hh.2)

theorem stableLevyFiniteStep_continuousAt_off_cuts (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (t : StableLevyJ1Time) (ht : t ∉ K) :
    ContinuousAt (fun x => f (stableLevyFiniteCutFloor K h0 x)) t := by
  apply continuousAt_const.congr_of_eventuallyEq
  filter_upwards [stableLevyFiniteCutFloor_eventually_constant K h0 t ht] with x hx
  exact congrArg f hx

theorem stableLevy_cadlag_unit_countable_discontinuities (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f) :
    {t | ¬ContinuousAt f t}.Countable := by
  classical
  have hex (n : ℕ) : ∃ K : Finset StableLevyJ1Time,∃ h0 : 0 ∈ K,
      ∀ t,dist (f (stableLevyFiniteCutFloor K h0 t)) (f t) < 1/((n : ℝ)+1) := by
    obtain ⟨K,h0,h1,hap⟩ := stableLevyCadlag_finite_step_uniform_approximation f hf
      (1/((n : ℝ)+1)) (by positivity)
    exact ⟨K,h0,hap⟩
  choose K h0 hap using hex
  let B : Set StableLevyJ1Time := ⋃ n : ℕ,(K n : Set StableLevyJ1Time)
  have hB : B.Countable := Set.countable_iUnion (fun n => (K n).countable_toSet)
  apply hB.mono
  intro t ht
  by_contra hnot
  apply ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := ((tendsto_order.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 (ε/3) (by positivity)).exists
  have htK : t ∉ K N := by
    intro hh
    exact hnot (Set.mem_iUnion.mpr ⟨N,hh⟩)
  have hcont := stableLevyFiniteStep_continuousAt_off_cuts (K N) (h0 N) f t htK
  filter_upwards [(Metric.tendsto_nhds.mp hcont) (ε/3) (by positivity)] with x hx
  have h₁ := hap N x
  have h₂ := hap N t
  rw [dist_comm] at h₁
  have h₃ := dist_triangle (f x) (f (stableLevyFiniteCutFloor (K N) (h0 N) x)) (f t)
  have h₄ := dist_triangle (f (stableLevyFiniteCutFloor (K N) (h0 N) x))
    (f (stableLevyFiniteCutFloor (K N) (h0 N) t)) (f t)
  linarith

theorem stableLevy_cadlag_unit_measurable (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f) : Measurable f :=
  measurable_of_countable_not_continuousAt (stableLevy_cadlag_unit_countable_discontinuities f hf)

end ProSto.Basics
