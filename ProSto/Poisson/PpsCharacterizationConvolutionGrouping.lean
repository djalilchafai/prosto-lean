import ProSto.Poisson.PpsCharacterizationRealConvolution

/-!
# Group the finite convolution into zero, one, and multiple jumps

Source: `ch-poisson.tex:899–904`. This module performs the finite-sum
reindexing that separates k=0, k=1, and k≥2 in the real-valued convolution.
The last sum remains an explicit residual; its uniform o(ε) estimate is a
separate tail argument.
-/

namespace ProSto.Poisson

open MeasureTheory ProbabilityTheory

/-- Split a finite sum over `0≤k≤m` into its first two atoms and the
multi-jump tail, for `m≥1`. -/
theorem sum_range_eq_zero_one_and_tail
    (m : ℕ) (hm : 0 < m) (f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (m + 1), f k) =
      f 0 + f 1 +
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k), f k := by
  let S := Finset.range (m + 1)
  have hsmall : S.filter (fun k => ¬ 2 ≤ k) = {0, 1} := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => 2 ≤ k) f, hsmall]
  simp [S, add_comm, add_assoc]

/-- The real finite convolution from `PpsCharacterizationRealConvolution`
rearranges into the exact source grouping. The residual is the sum of all
terms with at least two jumps. -/
theorem pps_real_finite_convolution_grouped
    (m : ℕ) (hm : 0 < m)
    (p : ℕ → ℝ) (q : ℕ → ℝ) (pNext : ℝ)
    (hConvolution : pNext =
      ∑ k ∈ Finset.range (m + 1), q k * p (m - k)) :
    pNext = q 0 * p m + q 1 * p (m - 1) +
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
        q k * p (m - k) := by
  rw [hConvolution, sum_range_eq_zero_one_and_tail m hm
    (fun k => q k * p (m - k))]
  simp

/-- Instantiation of the grouped sum with actual process marginals and
increment atom probabilities. -/
theorem pps_count_real_convolution_grouped
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : Ω → ℝ → ℕ) (delta : ℝ → ℝ → Ω → ℕ)
    (t ε : ℝ) (m : ℕ) (hm : 0 < m)
    (hN_t : Measurable (fun ω => N ω t))
    (hDelta : Measurable (delta t ε))
    (hAdd : ∀ᵐ ω ∂μ, N ω (t + ε) = N ω t + delta t ε ω)
    (hIndep : IndepFun (delta t ε)
      (fun ω => N ω t) μ) :
    ppsRealCountAtomProbability μ N (t + ε) m =
      ppsRealIncrementAtomProbability μ delta t ε 0 *
        ppsRealCountAtomProbability μ N t m +
      ppsRealIncrementAtomProbability μ delta t ε 1 *
        ppsRealCountAtomProbability μ N t (m - 1) +
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k => 2 ≤ k),
        ppsRealIncrementAtomProbability μ delta t ε k *
          ppsRealCountAtomProbability μ N t (m - k) := by
  have hConv := ppsRealCountAtomProbability_add_eq_finite_convolution_of_ae_add_indepFun
    μ N delta t ε m hN_t hDelta hAdd hIndep
  exact pps_real_finite_convolution_grouped m hm
    (fun j => ppsRealCountAtomProbability μ N t j)
    (fun k => ppsRealIncrementAtomProbability μ delta t ε k)
    (ppsRealCountAtomProbability μ N (t + ε) m) hConv

end ProSto.Poisson
