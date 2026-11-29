import ProSto.Brownian.ItoSourceContinuousOverlap

/-! Original-filtration gluing of continuous processes on growing initial
intervals. A pointwise limit of adapted random variables preserves raw
adaptation; countable simultaneous overlap agreement supplies continuous
paths on one full event, without completing the probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_growing_continuous_gluing
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (R : ℕ → ℝ≥0 → Ω → ℝ)
    (hA : ∀ n, StronglyAdapted F (R n))
    (hC : ∀ n, ∀ᵐ ω ∂P, Continuous (fun t => R n t ω))
    (hOverlap : ∀ m n : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      t ≤ min ((m : ℝ≥0)+1) ((n : ℝ≥0)+1) → R m t ω=R n t ω) :
    ∃ G : ℝ≥0 → Ω → ℝ, StronglyAdapted F G ∧
      (∀ᵐ ω ∂P, Continuous (fun t => G t ω)) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0)+1 → G t ω=R n t ω) ∧
      (∀ ω, (∀ n, R n 0 ω=0) → G 0 ω=0) := by
  let G (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop (fun n => R n t ω)
  have hGA : StronglyAdapted F G := fun t =>
    @StronglyMeasurable.limUnder ℕ Ω ℝ (F t) _ _ atTop _ (fun n ω => R n t ω) _ _
      (fun n => hA n t)
  have hO : ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ t : ℝ≥0,
      t ≤ min ((m : ℝ≥0)+1) ((n : ℝ≥0)+1) → R m t ω=R n t ω :=
    ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun n => hOverlap m n))
  have hG : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0)+1 → G t ω=R n t ω := by
    filter_upwards [hO] with ω hω n t ht
    have he : ∀ᶠ m : ℕ in atTop, R n t ω=R m t ω := by
      apply eventually_atTop.mpr
      refine ⟨n,?_⟩
      intro m hnm
      have hnm' : (n : ℝ≥0)+1 ≤ (m : ℝ≥0)+1 := by
        exact_mod_cast Nat.add_le_add_right hnm 1
      exact (hω m n t (le_min (ht.trans hnm') ht)).symm
    exact (tendsto_const_nhds.congr' he).limUnder_eq
  have hGC : ∀ᵐ ω ∂P, Continuous (fun t => G t ω) := by
    have hCC : ∀ᵐ ω ∂P, ∀ n : ℕ, Continuous (fun t => R n t ω) := ae_all_iff.mpr hC
    filter_upwards [hG,hCC] with ω hg hc
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt (t : ℝ)
    have ht : t < (n : ℝ≥0)+1 := by
      exact_mod_cast (hn.trans_le (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num)))
    apply (hc n).continuousAt.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht] with s hs
    exact hg n s hs.le
  refine ⟨G,hGA,hGC,hG,?_⟩
  intro ω h0
  change limUnder atTop (fun n => R n 0 ω)=0
  have he : (fun n => R n 0 ω)=(fun _ : ℕ => (0 : ℝ)) := funext h0
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)).limUnder_eq

end
end ProSto.Brownian
