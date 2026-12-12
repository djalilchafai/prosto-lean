import ProSto.Martingales.MartingaleCltCharacteristicLimit

/-! Continuous paths make the quadratic grid increments infinitesimal.
Convergence of their squared sum to one, together with its mean, supplies
the conditional Lindeberg bound for the martingale characteristic theorem. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Martingales
open scoped Topology
namespace ProSto.Brownian

theorem levy_array_lindeberg {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hm : ∀ n k, Measurable (X n k)) (h2 : ∀ n k, MemLp (X n k) 2 P)
    (hq : TendstoInMeasure P (fun n ω => ∑ k ∈ Finset.range n, (X n k ω)^2) atTop (fun _ => 1))
    (hqMean : ∀ᶠ n in atTop, (∫ ω, ∑ k ∈ Finset.range n, (X n k ω)^2 ∂P) = 1)
    (δ : ℝ) (hsmall : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k < n, |X n k ω| ≤ δ) :
    Tendsto (fun n => ∫ ω, martingaleCltArrayLindeberg P G X δ n ω ∂P) atTop (𝓝 0) := by
  let Q := fun n ω => ∑ k ∈ Finset.range n, (X n k ω)^2
  let L := fun n ω => ∑ k ∈ Finset.range n, martingaleCltTailSquare δ (X n k ω)
  let K := fun n ω => min (Q n ω - L n ω) 1
  have hl (n k) := martingaleCltTailSquare_integrable P (X n k) (hm n k) (h2 n k) δ
  have hiQ (n) : Integrable (Q n) P := integrable_finsetSum _ fun k _ => (h2 n k).integrable_sq
  have hiL (n) : Integrable (L n) P := integrable_finsetSum _ fun k _ => hl n k
  have hKL (n) : Integrable (K n) P := ((hiQ n).sub (hiL n)).inf (integrable_const 1)
  have hL0 (n ω) : 0 ≤ L n ω := Finset.sum_nonneg fun k _ => martingaleCltTailSquare_nonneg _ _
  have hLQ (n ω) : L n ω ≤ Q n ω := Finset.sum_le_sum fun k _ => martingaleCltTailSquare_le _ _
  have hK0 (n ω) : 0 ≤ K n ω := le_min (sub_nonneg.mpr (hLQ n ω)) zero_le_one
  have he (n) : (∫ ω, martingaleCltArrayLindeberg P G X δ n ω ∂P) = ∫ ω,L n ω ∂P := by
    unfold martingaleCltArrayLindeberg martingaleCltPrefix martingaleCltConditionalTail L
    rw [integral_finsetSum _ (fun _ _ => integrable_condExp),integral_finsetSum _ (fun k _ => hl n k)]
    exact Finset.sum_congr rfl fun k _ => integral_condExp ((G n).le k)
  have htK : Tendsto (fun n => ∫ ω,K n ω ∂P) atTop (𝓝 1) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms,hms,ha⟩ := (hq.comp hns).exists_seq_tendsto_ae
    refine ⟨ms,?_⟩
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => K (ns (ms n)) ω) atTop (𝓝 1) := by
      filter_upwards [ha,hsmall] with ω hh hω
      change Tendsto (fun n => Q (ns (ms n)) ω) atTop (𝓝 1) at hh
      apply Tendsto.congr' _ (show Tendsto (fun n => min (Q (ns (ms n)) ω) 1) atTop (𝓝 1) by
        simpa only [min_self] using hh.min (tendsto_const_nhds (x := (1:ℝ))))
      filter_upwards [(hns.comp hms.tendsto_atTop).eventually hω] with n hn
      have hz : L (ns (ms n)) ω = 0 := Finset.sum_eq_zero fun k hk => by
        exact ite_eq_right (show ¬δ < |X (ns (ms n)) k ω| from not_lt.mpr (hn k (Finset.mem_range.mp hk)))
      simp [K,hz]
    have ht := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1:ℝ))
      (fun n => (hKL (ns (ms n))).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hK0 _ _)]; exact (min_le_right _ _ : K (ns (ms n)) ω ≤ 1))
      hlim
    simpa only [integral_const,probReal_univ,one_smul,Function.comp_apply] using ht
  simp only [he]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n => ∫ ω,L n ω ∂P)
    (tendsto_const_nhds (x := (0:ℝ))) (show Tendsto (fun n => 1-∫ ω,K n ω ∂P) atTop (𝓝 0) by
      simpa only [sub_self] using htK.const_sub 1)
    (Eventually.of_forall fun n => integral_nonneg (hL0 n))
  filter_upwards [hqMean] with n hn
  have hle := integral_mono (hKL n) ((hiQ n).sub (hiL n))
    (fun ω => (min_le_left _ _ : K n ω ≤ Q n ω-L n ω))
  change (∫ ω,K n ω ∂P) ≤ ∫ ω,Q n ω-L n ω ∂P at hle
  rw [integral_sub (hiQ n) (hiL n),show (∫ ω,Q n ω ∂P) = 1 from hn] at hle
  linarith

end ProSto.Brownian
