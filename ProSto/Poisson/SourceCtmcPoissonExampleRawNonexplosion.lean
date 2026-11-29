import ProSto.Poisson.SourceNonExplosionCriterionStatement
import ProSto.Poisson.CtmcActualGeneratorRow

/-! Repair for ch-poisson.tex 1933–1934 ("Ce processus n'explose pas car la
diagonale de Q est constante, et donc bornée"): non-explosion for the RAW
original construction on `ℕ` (original Markov chain with kernel
`P(x,·)=δ_{x+1}`, original independent exponential array of constant
intensity `λ>0`, independent of the chain), with no non-explosion hypothesis
anywhere. The generator diagonal `Q(x,x) = -λ` of these raw data is computed,
and the bound `λ(x) = -Q(x,x) ≤ λ` is what feeds the criterion. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω]

theorem source_poisson_example_raw_nonexplosion (C : SourceMarkovProcess Ω ℕ)
    (hK : C.transition = sourcePoissonShiftKernel)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (lam : ℝ) (hlam : 0 < lam)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure lam) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    (∀ x, sourceCtmcGenerator (fun _ => lam) C.transition x x = -lam) ∧
    (∃ c : ℝ, ∀ x, -sourceCtmcGenerator (fun _ => lam) C.transition x x ≤ c) ∧
    C.measure {ω | nonExplosionTotalTime
      (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞} = 1 ∧
    ∀ᵐ ω ∂C.measure,
      nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω = ∞ ∧
      ∀ t : ℝ≥0, ∃! n : ℕ,
        sourcePoissonArrival (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) n ≤ t ∧
        (t : ℝ) < sourcePoissonArrival
          (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) (n+1) := by
  have hdiag (x : ℕ) : sourceCtmcGenerator (fun _ => lam) C.transition x x = -lam := by
    unfold sourceCtmcGenerator
    rw [hK]
    simp [sourcePoissonShiftKernel]
  have hrate : ∃ c : ℝ, ∀ x : ℕ, (fun _ : ℕ => lam) x ≤ c := by
    refine ⟨-sourceCtmcGenerator (fun _ => lam) C.transition 0 0, fun x => ?_⟩
    rw [hdiag]; simp
  have h := source_nonexplosion_recurrent_or_bounded_or_finite C A hA (fun _ => lam)
    (fun _ => hlam) hlaw hiA hZA (Or.inr (Or.inl hrate))
  exact ⟨hdiag, ⟨lam, fun x => by rw [hdiag]; simp⟩, h.1, h.2⟩

end ProSto.Poisson
