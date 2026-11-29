import ProSto.Poisson.PpsCharacterizationConvolutionGrouping

/-!
# Derive the finite convolution inputs from the process hypotheses

Source: `ch-poisson.tex:827–850, 899–904`. The process starts at zero, its
paths are almost surely nondecreasing, and disjoint increments are independent.
For fixed `0≤t` and `ε>0`, this module obtains the a.e. decomposition
`N_(t+ε)=N_t+(N_(t+ε)-N_t)` and independence of the future increment from
`N_t`: first use independence of the adjacent increments on `(0,t]` and
`(t,t+ε]`, then replace `N_t-N_0` by `N_t` using `N_0=0` almost surely.
The already proved finite convolution and k=0/1/tail regrouping are then
instantiated. Independence on adjacent intervals, rather than the desired
independence from `N_t`, is the explicit source hypothesis used here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

/-- Source assumption of independent increments, restricted to two adjacent
intervals; this is all the convolution step needs. -/
def PpsIndependentAdjacentIncrements
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : Ω → ℝ → ℕ) : Prop :=
  ∀ s t u : ℝ, 0 ≤ s → s ≤ t → t ≤ u →
    IndepFun (fun ω => N ω t - N ω s) (fun ω => N ω u - N ω t) μ

/-- The source finite convolution, grouped into zero, one and at least two
jumps, derived from `N₀=0`, a.e. monotone paths and independent adjacent
increments. -/
theorem pps_process_grouped_convolution_of_source_hypotheses
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ)
    (hNmeas : ∀ s : ℝ, 0 ≤ s → Measurable (fun ω => N ω s))
    (hNzero : ∀ᵐ ω ∂μ, N ω 0 = 0)
    (hMonotone : ∀ᵐ ω ∂μ,
      ∀ s u : ℝ, 0 ≤ s → s ≤ u → N ω s ≤ N ω u)
    (hIndependentAdjacent : PpsIndependentAdjacentIncrements μ N)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε)
    (m : ℕ) (hm : 0 < m) :
    ppsRealCountAtomProbability μ N (t + ε) m =
      ppsRealIncrementAtomProbability μ
          (fun s r ω => N ω (s + r) - N ω s) t ε 0 *
        ppsRealCountAtomProbability μ N t m +
      ppsRealIncrementAtomProbability μ
          (fun s r ω => N ω (s + r) - N ω s) t ε 1 *
        ppsRealCountAtomProbability μ N t (m - 1) +
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
        ppsRealIncrementAtomProbability μ
            (fun s r ω => N ω (s + r) - N ω s) t ε k *
          ppsRealCountAtomProbability μ N t (m - k) := by
  let Δ : Ω → ℕ := fun ω => N ω (t + ε) - N ω t
  have hΔmeas : Measurable Δ := by
    dsimp [Δ]
    have hN_t_meas := hNmeas t ht
    have hN_next_meas := hNmeas (t + ε) (by linarith)
    fun_prop
  have hN_t_meas : Measurable (fun ω => N ω t) := hNmeas t ht
  have hAdd : ∀ᵐ ω ∂μ, N ω (t + ε) = N ω t + Δ ω := by
    filter_upwards [hMonotone] with ω hω
    dsimp [Δ]
    calc
      N ω (t + ε) = (N ω (t + ε) - N ω t) + N ω t :=
        (Nat.sub_add_cancel (hω t (t + ε) ht (by linarith : t ≤ t + ε))).symm
      _ = N ω t + (N ω (t + ε) - N ω t) := Nat.add_comm _ _
  have hInitialIncrement_eq_count :
      (fun ω => N ω t - N ω 0) =ᵐ[μ] fun ω => N ω t := by
    filter_upwards [hNzero] with ω hω
    simp [hω]
  have hIncrementIndepCount : IndepFun Δ (fun ω => N ω t) μ := by
    have hAdjacent := hIndependentAdjacent 0 t (t + ε)
      (by norm_num) ht (by linarith)
    have hFutureIndependentInitialIncrement :
        IndepFun Δ (fun ω => N ω t - N ω 0) μ := by
      simpa [Δ, add_comm] using hAdjacent.symm
    exact hFutureIndependentInitialIncrement.congr
      (Filter.Eventually.of_forall fun _ => rfl) hInitialIncrement_eq_count
  have hGrouped := pps_count_real_convolution_grouped μ N
    (fun s r ω => N ω (s + r) - N ω s) t ε m hm
    hN_t_meas hΔmeas hAdd hIncrementIndepCount
  simpa [Δ, add_comm] using hGrouped

end ProSto.Poisson
