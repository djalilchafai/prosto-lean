import ProSto.Poisson.SourcePoissonCountingMap
import Mathlib.Topology.Order.Basic

/-! The total counting construction is right-continuous even on exceptional
waiting sequences: a finite first crossing stays the first crossing locally;
if no crossing exists, the default count stays zero at all later times. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonCount_rightLocallyConstant (w : ℕ → ℝ) (t : ℝ) :
    ∃ b : ℝ, t < b ∧ ∀ u, t ≤ u → u < b → sourcePoissonCount w u = sourcePoissonCount w t := by
  classical
  let p : ℝ → ℕ → Prop := fun s j => s < sourcePoissonArrival w (j+1) ∨
    (j = 0 ∧ ∀ k, ¬ s < sourcePoissonArrival w (k+1))
  have hex (s : ℝ) : ∃ j, p s j := by
    by_cases h : ∃ j, s < sourcePoissonArrival w (j+1)
    · exact h.imp fun _ hj => Or.inl hj
    · exact ⟨0, Or.inr ⟨rfl, by simpa using h⟩⟩
  have hcount (s : ℝ) : sourcePoissonCount w s = Nat.find (hex s) := by
    unfold sourcePoissonCount
    apply Nat.find_congr'
    intro j
    rfl
  simp_rw [hcount]
  let m := Nat.find (hex t)
  have hs : t < sourcePoissonArrival w (m+1) ∨
      (m = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1)) := Nat.find_spec (hex t)
  rcases hs with hs | ⟨hm, hs⟩
  · refine ⟨sourcePoissonArrival w (m+1), hs, fun u htu hub => ?_⟩
    change Nat.find (hex u) = m
    apply (Nat.find_eq_iff (hex u)).mpr
    constructor
    · exact Or.inl hub
    · intro j hj hjp
      have hmin : ¬ (t < sourcePoissonArrival w (j+1) ∨
          (j = 0 ∧ ∀ k, ¬ t < sourcePoissonArrival w (k+1))) := Nat.find_min (hex t) hj
      rcases hjp with hpass | ⟨_, hnone⟩
      · exact hmin (Or.inl (htu.trans_lt hpass))
      · exact hnone m hub
  · refine ⟨t+1, by linarith, fun u htu _ => ?_⟩
    change Nat.find (hex u) = m
    rw [hm]
    apply (Nat.find_eq_zero (hex u)).mpr
    exact Or.inr ⟨rfl, fun k hk => hs k (htu.trans_lt hk)⟩

theorem sourcePoissonPath_rightContinuous_all (w : ℕ → ℝ) (t : ℝ≥0) :
    ContinuousWithinAt (sourcePoissonPath w) (Ici t) t := by
  obtain ⟨b, hb, hconst⟩ := sourcePoissonCount_rightLocallyConstant w t
  have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t, (u : ℝ) < b :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hb)
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with u hu htu
  exact (hconst u (by exact_mod_cast htu) hu).symm

end ProSto.Poisson
