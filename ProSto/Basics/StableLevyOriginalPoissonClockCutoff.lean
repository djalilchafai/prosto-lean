import ProSto.Basics.StableLevyOriginalPoissonClockProbability

/-! A small actual clock deviation bounds the number of clock arrivals
before the terminal horizon by the explicit deterministic prefix. Thus
no unmatched later marks are silently omitted in finite-path comparison. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyOriginalPoissonClock_arrival_error (n : ℕ) (hn : 0 < n) (H : ℝ≥0)
    (w : SourcePoissonGoodClock) (δ : ℝ)
    (hclock : stableLevyOriginalPoissonClockMaximum n H w ≤ δ)
    (j : ℕ) (hj : j ≤ donskerFloorClock n H+1) :
    |sourcePoissonArrival w.val j-(j : ℝ)/(n : ℝ)| ≤ δ := by
  have hh : |sourcePoissonArrival w.val j-(j : ℝ)/stableLevyOriginalPoissonizationRate n| ≤ δ :=
    (stableLevyPoissonClock_arrival_error_le (stableLevyOriginalPoissonizationRate n)
      (donskerFloorClock n H) j hj w).trans hclock
  rwa [stableLevyOriginalPoissonizationRate_eq n hn] at hh

theorem stableLevyOriginalPoissonClock_count_cutoff (n : ℕ) (hn : 0 < n) (T : ℝ≥0)
    (w : SourcePoissonGoodClock) (δ : ℝ) (hδ : δ < 1)
    (hclock : stableLevyOriginalPoissonClockMaximum n (T+1) w ≤ δ) :
    sourcePoissonCount w.val T ≤ donskerFloorClock n (T+1)+1 := by
  let K := donskerFloorClock n (T+1)+1
  have hE := stableLevyOriginalPoissonClock_arrival_error n hn (T+1) w δ hclock K le_rfl
  have hKn : (T : ℝ)+1 < (K : ℝ)/(n : ℝ) := by
    apply (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    have hh := Nat.lt_floor_add_one ((n : ℝ)*((T : ℝ)+1))
    have hhr : (n : ℝ)*((T : ℝ)+1) < (K : ℝ) := by
      simpa only [K,donskerFloorClock,NNReal.coe_add,NNReal.coe_one,Nat.cast_add,Nat.cast_one] using hh
    nlinarith
  have harr : (T : ℝ) < sourcePoissonArrival w.val K := by
    have he := neg_le_of_abs_le hE
    linarith
  have hb := (sourcePoissonCount_eq_iff_bracket w.val T T.property
    w.property.1 w.property.2 (sourcePoissonCount w.val T)).mp rfl
  by_contra hc
  have hle : K ≤ sourcePoissonCount w.val T := (lt_of_not_ge hc).le
  have hh := (sourcePoissonArrival_strictMono w.val w.property.1).monotone hle
  exact (not_lt.mpr (hh.trans hb.1)) harr

end ProSto.Basics
