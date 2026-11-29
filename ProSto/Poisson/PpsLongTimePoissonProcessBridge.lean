import ProSto.Poisson.PpsLongTimePoissonLGN

/-!
# Source-facing bridge from Poisson increments to the long-time LGN

Source: `ch-poisson.tex`, `pps-carac` property (iii), then the proof of
`pps-lgn-tlc`, lines 985–992. The characterization property gives the law
and independence of disjoint increments. This module specializes that
property to unit intervals, derives the integer-time telescoping identity,
and invokes the already proved integer-part squeeze. The missing formal proof
of `pps-carac` itself is not claimed here.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Poisson

/-- Apply the source's independent stationary Poisson-increment property to
unit intervals and derive the source's continuous-time strong law. The
increment-law and independence hypotheses are precisely the unit-interval
specialization of `pps-carac` (iii); `hStart` and `hMono` are the stated
initial-value and path hypotheses of the source process. -/
theorem ae_tendsto_count_ratio_of_poisson_unit_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : ℝ≥0 → Ω → ℕ) (ell : ℝ)
    -- The source theorems `pps-carac` and `pps-lgn-tlc` assume λ > 0.
    (hRate : 0 < ell)
    -- Initial value and monotone paths: hypotheses of `pps-carac`, theorem
    -- statement immediately preceding properties (i)–(iii), lines 827–833.
    (hStart : N 0 =ᵐ[μ] fun _ => 0)
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun t : ℝ≥0 => N t ω))
    -- Unit-interval specialization of independent stationary Poisson
    -- increments, `pps-carac` (iii), lines 839–843.
    (hIncrementLaw : ∀ k : ℕ,
      HasLaw (fun ω => (N ((k + 1 : ℕ) : ℝ≥0) ω : ℝ) -
        (N (k : ℝ≥0) ω : ℝ))
        (realPoissonUnitLaw (Real.toNNReal ell)) μ)
    (hIncrementIndep : Pairwise (fun i j : ℕ =>
      IndepFun
        (fun ω => (N ((i + 1 : ℕ) : ℝ≥0) ω : ℝ) - (N (i : ℝ≥0) ω : ℝ))
        (fun ω => (N ((j + 1 : ℕ) : ℝ≥0) ω : ℝ) - (N (j : ℝ≥0) ω : ℝ)) μ)) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℝ≥0 => (N t ω : ℝ) / (t : ℝ)) atTop (𝓝 ell) := by
  let Nreal : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω : ℝ)
  let Nnat : ℕ → Ω → ℝ := fun n ω => (N (n : ℝ≥0) ω : ℝ)
  let X : ℕ → Ω → ℝ := fun k ω =>
    (N ((k + 1 : ℕ) : ℝ≥0) ω : ℝ) - (N (k : ℝ≥0) ω : ℝ)
  have hNzero : Nnat 0 =ᵐ[μ] fun _ => 0 := by
    filter_upwards [hStart] with ω hω
    simp [Nnat, hω]
  have hDecomp : ∀ n, Nnat n = fun ω => Nnat 0 ω + ∑ k ∈ Finset.range n, X k ω := by
    intro n
    funext ω
    induction n with
    | zero => simp [Nnat]
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hstep : Nnat (n + 1) ω = Nnat n ω + X n ω := by
          change (N ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) =
            (N (n : ℝ≥0) ω : ℝ) +
              ((N ((n + 1 : ℕ) : ℝ≥0) ω : ℝ) - (N (n : ℝ≥0) ω : ℝ))
          ring
        calc
          Nnat (n + 1) ω = Nnat n ω + X n ω := hstep
          _ = (Nnat 0 ω + ∑ k ∈ Finset.range n, X k ω) + X n ω := by rw [ih]
          _ = Nnat 0 ω + (∑ k ∈ Finset.range n, X k ω + X n ω) := by ring
  have hLaw : ∀ i, HasLaw (X i) (realPoissonUnitLaw (Real.toNNReal ell)) μ := by
    intro i
    exact hIncrementLaw i
  have hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ) := by
    simpa [X] using hIncrementIndep
  have hMonoReal : ∀ᵐ ω ∂μ, Monotone (fun t : ℝ≥0 => Nreal t ω) := by
    filter_upwards [hMono] with ω hω
    change Monotone (fun t : ℝ≥0 => (N t ω : ℝ))
    intro s t hst
    have hnat : N s ω ≤ N t ω := hω hst
    change (N s ω : ℝ) ≤ (N t ω : ℝ)
    exact_mod_cast hnat
  have hRestriction' : ∀ n : ℕ, Nreal (n : ℝ≥0) = Nnat n := by
    intro n
    rfl
  simpa [Nreal] using
    (ae_tendsto_continuous_count_ratio_of_iid_increments
      Nreal Nnat X ell hRestriction' hMonoReal hNzero hDecomp hRate.le hLaw hIndep)

end ProSto.Poisson
