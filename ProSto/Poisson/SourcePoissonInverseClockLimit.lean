import ProSto.Poisson.SourcePoissonNaturalPast
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! The alternative proof printed in `pps-lgn-tlc`: invert the actual arrival
clock after applying the strong law to the waiting times. No probabilistic
limit or bracket is assumed by a process theorem; this is a deterministic
lemma about the actual counting construction. -/
open Filter
open scoped Topology NNReal
namespace ProSto.Poisson

theorem sourcePoissonCount_tendsto_atTop (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    Tendsto (fun t : ℝ≥0 => sourcePoissonCount w t) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  have ht : ∀ᶠ t : ℝ≥0 in atTop, sourcePoissonArrival w n ≤ (t : ℝ) :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually_ge_atTop _
  filter_upwards [ht] with t ht
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl
  by_contra hn
  have hlt : sourcePoissonCount w t + 1 ≤ n := by omega
  have hm := (sourcePoissonArrival_strictMono w hp).monotone hlt
  linarith [hb.2]

theorem sourcePoissonCount_ratio_of_arrival_ratio (w : ℕ → ℝ)
    (hp : ∀ i, 0 < w i) (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n : ℕ => sourcePoissonArrival w n / (n : ℝ))
      atTop (𝓝 a)) :
    Tendsto (fun t : ℝ≥0 => (sourcePoissonCount w t : ℝ) / (t : ℝ))
      atTop (𝓝 (1/a)) := by
  let N : ℝ≥0 → ℕ := fun t => sourcePoissonCount w t
  have hN : Tendsto N atTop atTop := sourcePoissonCount_tendsto_atTop w hp hu
  have hNs : Tendsto (fun t => N t + 1) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_succ _) hN
  have hlow : Tendsto (fun t => sourcePoissonArrival w (N t) / (N t : ℝ))
      atTop (𝓝 a) := hlim.comp hN
  have hhigh : Tendsto (fun t => sourcePoissonArrival w (N t+1) / ((N t+1 : ℕ) : ℝ))
      atTop (𝓝 a) := hlim.comp hNs
  have hcast : Tendsto (fun t => (N t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hfactor : Tendsto (fun t => ((N t+1 : ℕ) : ℝ)/(N t : ℝ)) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero.comp hcast
    have hs : Tendsto (fun t => (1 : ℝ) + (N t : ℝ)⁻¹) atTop (𝓝 (1+0)) :=
      tendsto_const_nhds.add hi
    apply (show Tendsto _ atTop (𝓝 (1 : ℝ)) from by simpa using hs).congr'
    filter_upwards [hcast.eventually_gt_atTop 0] with t ht
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
  have hupper : Tendsto (fun t => sourcePoissonArrival w (N t+1)/(N t : ℝ))
      atTop (𝓝 a) := by
    have hm := hhigh.mul hfactor
    apply (show Tendsto _ atTop (𝓝 a) from by simpa using hm).congr'
    filter_upwards [hcast.eventually_gt_atTop 0] with t ht
    have hs : ((N t+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have htime : Tendsto (fun t : ℝ≥0 => (t : ℝ)/(N t : ℝ)) atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupper
    · filter_upwards [hcast.eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right
        ((sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl).1 ht.le
    · filter_upwards [hcast.eventually_gt_atTop 0] with t ht
      exact div_le_div_of_nonneg_right
        ((sourcePoissonCount_eq_iff_bracket w t t.prop hp hu _).mp rfl).2.le ht.le
  simpa only [one_div, inv_div] using htime.inv₀ (ne_of_gt ha)

end ProSto.Poisson
