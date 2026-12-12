import ProSto.Markov.SourceSetVisitCounts
import ProSto.Markov.SourceConditioningAtInitialState
import ProSto.Markov.GreenOccupationExpectationSource
import Mathlib.Data.Matrix.Basic

/-! The Green occupation identities of `ch-markov.tex`, lines 700–710,
for both extended-natural visit counts on the original sample space. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*} [Countable E] [DecidableEq E]

/-- The identity kernel contributes the time-zero visit, also on countably
infinite state spaces. -/
theorem greenVisit_identity_matrix (K : E → E → ℝ≥0∞) :
    Matrix.of (kernelGreenPotential K) = 1 + Matrix.of (kernelGreenPotentialStar K) := by
  ext x y
  have h : kernelGreenPotential K x y = countableKernelPower K 0 x y + kernelGreenPotentialStar K x y :=
    tsum_eq_zero_add' CompleteLattice.summable
  change kernelGreenPotential K x y = (1 : Matrix E E ℝ≥0∞) x y + kernelGreenPotentialStar K x y
  simpa only [countableKernelPower, Matrix.one_apply] using h

/-- The time-zero contribution is finite, so the two potentials are
infinite on exactly the same entries. -/
theorem greenVisit_infinite_iff (K : E → E → ℝ≥0∞) (x y : E) :
    kernelGreenPotential K x y = ⊤ ↔ kernelGreenPotentialStar K x y = ⊤ := by
  have he := congrFun (congrFun (greenVisit_identity_matrix K) x) y
  change kernelGreenPotential K x y = (1 : Matrix E E ℝ≥0∞) x y + kernelGreenPotentialStar K x y at he
  rw [he, Matrix.one_apply, ENNReal.add_eq_top]
  by_cases h : x = y <;> simp [h]

variable [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] in
/-- Tonelli identifies the expectation of the native extended-natural count
with the sum of one-time marginals from any deterministic time onward. -/
private theorem visitMean_from_marginals (μ : Measure Ω) (X : Ω → ℕ → E)
    (hX : ∀ n, Measurable (fun ω => X ω n)) (y : E) (a : ℕ) :
    (∫⁻ ω, (setVisitCountFrom {y} a (X ω) : ℝ≥0∞) ∂μ) = ∑' n : ℕ, μ {ω | X ω (n+a) = y} := by
  simp_rw [setVisitCount_realSum]
  have hmeas (n : ℕ) : Measurable (fun ω => ({y} : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (X ω (n+a))) :=
    (measurable_const.indicator (measurableSet_singleton y)).comp (hX (n+a))
  rw [lintegral_tsum (fun n => (hmeas n).aemeasurable)]
  apply tsum_congr
  intro n
  let A := {ω | X ω (n+a) = y}
  have hA : MeasurableSet A := (measurableSet_singleton y).preimage (hX (n+a))
  have hEq : (fun ω => ({y} : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (X ω (n+a))) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    simp [A, Set.indicator]
  rw [hEq, lintegral_indicator hA]
  simp [A]

/-- The complete source display for every initial state and every target
of a chain started at x. The integrals allow infinite mean occupation. -/
theorem source_greenVisit_display (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = constructCmPointInitialLaw x) :
    let K := S.transition
    let mean (a : ℕ) := ∫⁻ ω, (setVisitCountFrom {y} a (S.trajectory ω) : ℝ≥0∞) ∂S.measure
    kernelGreenPotentialStar K x y = mean 1 ∧
    mean 1 = ∑' n : ℕ, countableKernelPower K (n+1) x y ∧
    kernelGreenPotential K x y = mean 0 ∧
    mean 0 = ∑' n : ℕ, countableKernelPower K n x y ∧
    kernelGreenPotential K x y = ((1 : Matrix E E ℝ≥0∞) + Matrix.of (kernelGreenPotentialStar K)) x y := by
  have hm (n : ℕ) : S.measure {ω | S.trajectory ω n = y} = countableKernelPower S.transition n x y := by
    rw [sourceMarkovProcess_marginal, hstart]
    simp [constructCmPointInitialLaw]
  have h (a : ℕ) := (visitMean_from_marginals S.measure S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) y a).trans (tsum_congr (fun n => hm (n+a)))
  exact ⟨(h 1).symm, h 1, (h 0).symm, h 0, congrFun (congrFun (greenVisit_identity_matrix S.transition) x) y⟩

/-- For an arbitrary initial distribution with positive mass at x,
ordinary original-space conditioning on X₀=x gives the same two Green means. -/
theorem source_greenVisit_conditional (S : SourceMarkovProcess Ω E) (x y : E) (hx : 0 < S.initialLaw x) :
    let Q := S.measure[|{ω | S.trajectory ω 0 = x}]
    kernelGreenPotentialStar S.transition x y =
        (∫⁻ ω, (setVisitCountFrom {y} 1 (S.trajectory ω) : ℝ≥0∞) ∂Q) ∧
    kernelGreenPotential S.transition x y =
        (∫⁻ ω, (setVisitCountFrom {y} 0 (S.trajectory ω) : ℝ≥0∞) ∂Q) := by
  obtain ⟨R, hQ, hX, hK, hν, _⟩ := source_initial_condition_gives_point_start S x hx
  have hstart : R.initialLaw = constructCmPointInitialLaw x := by
    rw [hν]
    funext z
    by_cases hz : z = x <;> simp [constructCmPointInitialLaw, hz]
  have h := source_greenVisit_display R x y hstart
  dsimp only at h
  rw [hK, hX, hQ] at h
  exact ⟨h.1, h.2.2.1⟩

end ProSto.Markov
