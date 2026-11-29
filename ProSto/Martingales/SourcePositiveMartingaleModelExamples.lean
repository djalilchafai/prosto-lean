import ProSto.Martingales.SourceL1ConvergenceRemarks

/-!
# Pólya urn and Wright–Fisher: convergence of the actual model martingales

Source: `ch-martingales.tex`, remark lines 1914–1918 ("C'est le cas notamment
pour le modèle des urnes de Pólya et celui de Wright–Fisher").
Repair of the stage `martingales-l1-convergence-remarks`: the convergence is
stated for the same process `S` that carries the full original model
(recursion driven by the uniforms, transition law, martingale property), as
given by the accepted theorems `source_polya_urn_proportion` and
`source_wright_fisher_martingale`.
-/

open Filter MeasureTheory ProbabilityTheory ProSto.Markov
open scoped Topology ENNReal ProbabilityTheory

namespace ProSto.Martingales

/-- The original Pólya urn: the urn chain driven by `U`, its proportion
martingale, and the a.s. convergence of that proportion to an integrable
variable, all for one and the same process `S`. -/
theorem source_polya_urn_model_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → unitInterval)
    (hm : ∀ n, Measurable (U n)) (hi : iIndepFun U P) (hu : ∀ n, HasLaw (U n) volume P) :
    ∃ S : SourceMarkovProcess Ω (ℕ × ℕ), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = (1,1)) ∧
      (let X := fun n ω => S.trajectory ω n
       let M := fun n ω => ((X n ω).1 : ℝ) / ((n:ℝ)+2)
       (∀ n ω, (X n ω).1 + (X n ω).2 = n+2 ∧
          M n ω = ((X n ω).1 : ℝ) / ((X n ω).1 + (X n ω).2) ∧
          0 ≤ M n ω ∧ M n ω ≤ 1) ∧
       (∀ n ω, X (n+1) ω =
         ((X n ω).1 + if (U n ω : ℝ) ≤ M n ω then 1 else 0,
          (X n ω).2 + if M n ω < (U n ω : ℝ) then 1 else 0)) ∧
       Martingale M (sourceMarkovProcessFiltration S) P ∧
       ∃ L : Ω → ℝ, Integrable L P ∧
         ∀ᵐ ω ∂P, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) := by
  obtain ⟨S, hP, h0, hbd, hrec, hmart⟩ := source_polya_urn_proportion P U hm hi hu
  refine ⟨S, hP, h0, hbd, hrec, hmart, ?_⟩
  obtain ⟨_, _, ⟨L, hL, hc⟩, _⟩ := source_positive_martingale_converges _ _ hmart
    (fun n => Eventually.of_forall fun ω => (hbd n ω).2.2.1)
  exact ⟨L, hL, hc⟩

/-- The original Wright–Fisher model: the chain driven by `V`, its conditional
binomial reproduction law, the count martingale, and the a.s. convergence of
that count to an integrable variable, all for one and the same process `S`. -/
theorem source_wright_fisher_model_converges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : ℕ) [NeZero N] (V : (j : ℕ) → Ω → WrightFisherDriver N j)
    (hm : ∀ j, Measurable (V j)) (hi : iIndepFun V P)
    (hu : ∀ j : ℕ, HasLaw (V (j+1)) (Measure.pi (fun _ : Fin N => (volume : Measure unitInterval))) P) :
    ∃ S : SourceMarkovProcess Ω (Fin (N+1)), S.measure = P ∧
      (∀ ω, S.trajectory ω 0 = V 0 ω) ∧
      (∀ n ω, (S.trajectory ω (n+1)).val =
        ∑ i : Fin N, if ((V (n+1) ω i : unitInterval) : ℝ) ≤ (S.trajectory ω n).val / (N:ℝ) then 1 else 0) ∧
      (∀ n (a : Fin (n+1) → Fin (N+1)),
        let H := {ω | ∀ i : Fin (n+1), S.trajectory ω i.val = a i}
        P H ≠ 0 → (P[|H]).map (fun ω => (S.trajectory ω (n+1)).val) =
          Bin(N,wrightFisherFrequency (a (Fin.last n)))) ∧
      Martingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) P ∧
      ∃ L : Ω → ℝ, Integrable L P ∧
        ∀ᵐ ω ∂P, Tendsto (fun n => ((S.trajectory ω n).val : ℝ)) atTop (𝓝 (L ω)) := by
  obtain ⟨S, hP, h0, hrec, hlaw, hmart⟩ := source_wright_fisher_martingale P N V hm hi hu
  refine ⟨S, hP, h0, hrec, hlaw, hmart, ?_⟩
  obtain ⟨_, _, ⟨L, hL, hc⟩, _⟩ := source_positive_martingale_converges _ _ hmart
    (fun n => Eventually.of_forall fun ω => Nat.cast_nonneg _)
  exact ⟨L, hL, hc⟩

end ProSto.Martingales
