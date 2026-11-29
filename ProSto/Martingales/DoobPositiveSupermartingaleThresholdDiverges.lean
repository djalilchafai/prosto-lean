import ProSto.Martingales.DoobPositiveSupermartingaleStoppedEnergyAssembly

/-!
# The source drift threshold eventually exceeds each fixed horizon

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1777–1784.
For a fixed path and finite horizon, only finitely many values
`A (k+1)` with `k≤n` matter. They are bounded by a natural threshold, so the
first crossing time `T_R` is larger than `n` once the real threshold R is
large enough. This gives the pathwise `T_R→∞` assertion used before Fatou.
-/

open Filter

namespace ProSto.Martingales

/-- For each path and finite horizon, an integer threshold larger than all
the relevant drift values prevents `T_R` from stopping by that horizon. -/
theorem doobPositiveDriftThreshold_eventually_after_horizon
    {Ω : Type*} (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∀ᶠ r : ℕ in atTop,
      ¬ doobPositiveDriftTruncationTime A (r : ℝ) ω ≤ n := by
  classical
  obtain ⟨k₀, hk₀, hmax⟩ :=
    Finset.exists_max_image (Finset.range (n + 1))
      (fun k => A (k + 1) ω) ⟨0, Finset.mem_range.mpr (by omega)⟩
  let threshold : ℕ := ⌈max 0 (A (k₀ + 1) ω)⌉₊
  have hvalue (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      A (k + 1) ω ≤ (threshold : ℝ) := by
    calc
      A (k + 1) ω ≤ A (k₀ + 1) ω := hmax k hk
      _ ≤ max 0 (A (k₀ + 1) ω) := le_max_right _ _
      _ ≤ (threshold : ℝ) := Nat.le_ceil _
  filter_upwards [eventually_ge_atTop threshold] with r hr
  have hNoCross : ¬ ∃ k ∈ Finset.range (n + 1), (r : ℝ) < A (k + 1) ω := by
    rintro ⟨k, hk, hcross⟩
    have hle : A (k + 1) ω ≤ (r : ℝ) :=
      le_trans (hvalue k hk) (Nat.cast_le.mpr hr)
    exact (not_lt_of_ge hle) hcross
  intro hStopped
  exact hNoCross <| (doobPositiveDriftTruncationTime_le_iff A
    (r : ℝ) n ω).mp hStopped

/-- Along integer thresholds, the stopped martingale agrees eventually with
the unstopped value at every fixed finite time. -/
theorem doobPositiveMartingaleStoppedAt_natThreshold_eventually_eq
    {Ω : Type*} (M A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∀ᶠ r : ℕ in atTop,
      doobPositiveMartingaleStoppedAt M
        (doobPositiveDriftTruncationTime A (r : ℝ)) n ω = M n ω := by
  filter_upwards
    [doobPositiveDriftThreshold_eventually_after_horizon A n ω] with r hr
  dsimp [doobPositiveMartingaleStoppedAt]
  cases hT : doobPositiveDriftTruncationTime A (r : ℝ) ω with
  | top => simp
  | coe t =>
      have htn : n < t := by
        by_contra h
        have : (↑t : WithTop ℕ) ≤ n := by exact_mod_cast Nat.le_of_not_gt h
        exact hr (by simpa [hT] using this)
      change M (min n t) ω = M n ω
      simp [Nat.min_eq_left (Nat.le_of_lt htn)]

end ProSto.Martingales
