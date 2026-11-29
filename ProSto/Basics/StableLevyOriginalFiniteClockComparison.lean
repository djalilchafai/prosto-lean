import ProSto.Basics.StableLevyOriginalActiveJumpSet
import ProSto.Basics.StableLevyOriginalPoissonClockCutoff
import ProSto.Basics.StableLevyJ1InactiveHorizonJumps

/-! Actual original mark arrays have a quantitative finite-path J1 clock
comparison off the derived clock-deviation and terminal-window events.
The active set and every matching/interiority condition are constructed
from the original marks and actual positive nonexplosive clock. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyOriginal_finite_clock_comparison {Ω : Type*}
    (X : ℕ → Ω → ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) (k : ℕ)
    (hk : k ≤ donskerFloorClock n (T+1)+1) (w : SourcePoissonGoodClock) (ω : Ω)
    (hclock : stableLevyOriginalPoissonClockMaximum n (T+1) w ≤ δ)
    (hbad : ω ∉ stableLevyOriginalFiniteWindowBadEvent X a ε n
      (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ))) (c : ℝ) :
    let A := stableLevyOriginalActiveJumpSet X a ε n k T ω
    dist
      (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath
        (fun j : Fin k => sourcePoissonArrival w.val (j.val+1)/(T : ℝ))
        (fun j => stableLevyOriginalLargeTransform a ε n (X j.val ω))))
      (stableLevyJ1AddLinearDrift c (stableLevyJ1RealFiniteJumpPath
        (fun j : Fin k => stableLevyOriginalDeterministicJumpTime n j.val/(T : ℝ))
        (fun j => stableLevyOriginalLargeTransform a ε n (X j.val ω)))) ≤
      (1+|c|)*(3 : ℝ)^A.card*(A.card : ℝ)*(δ/(T : ℝ)) := by
  classical
  let A := stableLevyOriginalActiveJumpSet X a ε n k T ω
  let u := fun j : Fin k => stableLevyOriginalDeterministicJumpTime n j.val/(T : ℝ)
  let v := fun j : Fin k => sourcePoissonArrival w.val (j.val+1)/(T : ℝ)
  let z := fun j : Fin k => stableLevyOriginalLargeTransform a ε n (X j.val ω)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hTR : (0 : ℝ) < T := hT
  have hE (j : Fin k) : |sourcePoissonArrival w.val (j.val+1)-stableLevyOriginalDeterministicJumpTime n j.val| ≤ δ := by
    simpa only [stableLevyOriginalDeterministicJumpTime,Nat.cast_add,Nat.cast_one] using
      stableLevyOriginalPoissonClock_arrival_error n hn (T+1) w δ hclock (j.val+1) (by omega)
  have hgap (j : Fin k) (hj : X j.val ω ∈ stableLevyLargeJumpEvent (a n) ε) :
      2*δ < |stableLevyOriginalDeterministicJumpTime n j.val-(T : ℝ)| :=
    stableLevyOriginal_boundary_gap X a ε n hn T (2*δ) T.property (by positivity) ω hbad j.val hj
  have hpos (j : Fin k) : 0 < sourcePoissonArrival w.val (j.val+1) := by
    have hh := sourcePoissonArrival_strictMono w.val w.property.1 (Nat.succ_pos j.val)
    simpa only [sourcePoissonArrival,Finset.sum_range_zero] using hh
  have hum : StrictMono u := by
    intro i j hij
    apply (div_lt_div_iff_of_pos_right hTR).mpr
    apply (div_lt_div_iff_of_pos_right hnR).mpr
    exact_mod_cast (Nat.succ_lt_succ hij)
  have hvm : StrictMono v := by
    intro i j hij
    exact (div_lt_div_iff_of_pos_right hTR).mpr
      (sourcePoissonArrival_strictMono w.val w.property.1 (Nat.succ_lt_succ hij))
  have hui (j : Fin k) (hj : j ∈ A) : 0 < u j ∧ u j < 1 := by
    have hh := (Finset.mem_filter.mp hj).2
    constructor
    · dsimp only [u,stableLevyOriginalDeterministicJumpTime]
      positivity
    · exact (div_lt_one hTR).mpr hh.2
  have hvi (j : Fin k) (hj : j ∈ A) : 0 < v j ∧ v j < 1 := by
    have hh := (Finset.mem_filter.mp hj).2
    have hg := hgap j hh.1
    rw [abs_of_nonpos (sub_nonpos.mpr hh.2.le)] at hg
    have he := le_of_abs_le (hE j)
    exact ⟨div_pos (hpos j) hTR,(div_lt_one hTR).mpr (by linarith)⟩
  have huout (j : Fin k) (hj : j ∉ A) : z j = 0 ∨ 1 < u j := by
    by_cases hm : X j.val ω ∈ stableLevyLargeJumpEvent (a n) ε
    · right
      have ht : ¬stableLevyOriginalDeterministicJumpTime n j.val < (T : ℝ) := by
        intro htime
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,htime⟩)
      have hg := hgap j hm
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))] at hg
      exact (one_lt_div hTR).mpr (by linarith)
    · left
      exact Set.indicator_of_notMem hm _
  have hvout (j : Fin k) (hj : j ∉ A) : z j = 0 ∨ 1 < v j := by
    by_cases hm : X j.val ω ∈ stableLevyLargeJumpEvent (a n) ε
    · right
      have ht : ¬stableLevyOriginalDeterministicJumpTime n j.val < (T : ℝ) := by
        intro htime
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm,htime⟩)
      have hg := hgap j hm
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))] at hg
      have he := neg_le_of_abs_le (hE j)
      exact (one_lt_div hTR).mpr (by linarith)
    · left
      exact Set.indicator_of_notMem hm _
  have hclose (j : Fin k) (_hj : j ∈ A) : |u j-v j| ≤ δ/(T : ℝ) := by
    dsimp only [u,v]
    rw [← sub_div,abs_div,abs_of_pos hTR]
    apply div_le_div_of_nonneg_right _ hTR.le
    simpa only [abs_sub_comm] using hE j
  exact stableLevyJ1_active_horizon_clock_distance k u v z A hum hvm hui hvi huout hvout
    (δ/(T : ℝ)) (by positivity) hclose c

end ProSto.Basics
