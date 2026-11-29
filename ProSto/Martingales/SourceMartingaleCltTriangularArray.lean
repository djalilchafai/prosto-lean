import ProSto.Martingales.MartingaleCltFullSourceTheorem

/-!
# Martingale CLT for triangular arrays of martingale increments

Source: `ch-martingales.tex`, lines 2714–2717:
“La preuve permet d'établir plus généralement un TLC pour un tableau
triangulaire d'incréments de martingales, avec une filtration pour chaque
ligne, c'est-à-dire pour `M_n := ∑_{k=1}^n Δ_{n,k}` où
`E(Δ_{n,k} | ℱ_{n,k-1}) = 0`.”

Indexing: row `n` has the filtration `ℱ n` and the increments
`Δ_{n,k+1} = X n k` (`k = 0, …, n-1`), with `X n k` measurable for
`ℱ n (k+1)`, square integrable, and `E(X n k | ℱ n k) = 0`. The analogues of the
hypotheses of theorem `tlcmart` (already normalised, i.e. `σ_n = 1`, which is
no loss of generality since the rows are arbitrary) are
(i) `∑_{k<n} E(X_{n,k}^2 | ℱ_{n,k}) → 1` in probability and
(ii) `∑_{k<n} E(X_{n,k}^2 1_{|X_{n,k}| > ε} | ℱ_{n,k}) → 0` in probability for
every `ε > 0`. Conclusion: `M_n = ∑_{k<n} X_{n,k} → N(0,1)` in law.

The proof is the proof of `tlcmart` in the project
(`tlcmart_full_source_theorem`), whose localisation and characteristic
function steps are already written for arrays with one filtration per row:
`martingaleClt_localization_reduction`, `martingaleClt_bounded_array_theorem`,
`martingaleClt_distribution_transfer_of_localization`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Lines 2714–2717: the CLT for a triangular array of martingale increments,
with a filtration for each row. -/
theorem source_martingale_clt_triangular_array (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (X n k))
    (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (hmean : ∀ n k, P[X n k | ℱ n k] =ᵐ[P] 0)
    (hV : TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range n, P[fun ω => (X n k ω) ^ 2 | ℱ n k] ω)
      atTop (fun _ => 1))
    (hL : ∀ ε : ℝ, 0 < ε → TendstoInMeasure P
      (fun n ω => ∑ k ∈ Finset.range n,
        P[fun ω => if ε < |X n k ω| then (X n k ω) ^ 2 else 0 | ℱ n k] ω)
      atTop (0 : Ω → ℝ)) :
    TendstoInDistribution (fun n ω => ∑ k ∈ Finset.range n, X n k ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hXm : ∀ n k, Measurable (X n k) := fun n k =>
    ((hXs n k).mono ((ℱ n).le (k + 1))).measurable
  have hr := martingaleClt_localization_reduction P ℱ X hXm hX2 hV hL 2 (by norm_num)
  obtain ⟨_, hY2, hYV, hYvar, hYL, hchange⟩ := hr
  have hYs : ∀ n k, StronglyMeasurable[ℱ n (k + 1)]
      (martingaleCltLocalizedIncrement P (ℱ n) (X n) 2 k) := fun n k =>
    martingaleCltLocalizedIncrement_stronglyMeasurable P (ℱ n) (X n) 2 k (hXs n k)
  have hYmean : ∀ n k, P[martingaleCltLocalizedIncrement P (ℱ n) (X n) 2 k | ℱ n k] =ᵐ[P] 0 :=
    fun n k => martingaleCltLocalizedIncrement_mean_zero P (ℱ n) (X n) 2 k
      ((hX2 n k).integrable (by norm_num)) (hmean n k)
  have hT := martingaleClt_bounded_array_theorem P ℱ
    (fun n => martingaleCltLocalizedIncrement P (ℱ n) (X n) 2)
    hYs hY2 hYmean 2 (by norm_num) (fun n => (hYV n).mono fun _ h => h.2) hYvar hYL
  refine martingaleClt_distribution_transfer_of_localization P
    (fun n ω => ∑ k ∈ Finset.range n, X n k ω)
    (fun n ω => martingaleCltPrefix
      (fun k => martingaleCltLocalizedIncrement P (ℱ n) (X n) 2 k ω) n)
    (fun n => (Finset.measurable_sum _ fun k _ => hXm n k).aemeasurable) ?_ hT
  convert hchange using 1
  funext n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, martingaleCltPrefix]
  exact ne_comm

end ProSto.Martingales
