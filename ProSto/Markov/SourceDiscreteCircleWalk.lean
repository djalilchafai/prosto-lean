import ProSto.Markov.SourceIntegerWalkToeplitz
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! The random walk on the discrete circle obtained by reducing the
integer walk modulo r, `ch-markov.tex` lines 453–455. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

/-- Both integer steps are pushed onto their residues; in the small cyclic
groups the two destination atoms can coincide. -/
noncomputable def discreteCircleKernel (r : ℕ) [NeZero r] (p : ℝ≥0∞) :
    Kernel (ZMod r) (ZMod r) :=
  Kernel.ofFunOfCountable fun z => p • Measure.dirac (z + 1) + (1 - p) • Measure.dirac (z - 1)

theorem discreteCircleKernel_markov (r : ℕ) [NeZero r] (p : ℝ≥0∞) (hp : p ≤ 1) :
    IsMarkovKernel (discreteCircleKernel r p) := by
  constructor
  intro z
  constructor
  change (p • Measure.dirac (z + 1) + (1 - p) • Measure.dirac (z - 1)) Set.univ = 1
  simp [hp]

theorem discreteCircleKernel_atom (r : ℕ) [NeZero r] (p : ℝ≥0∞) (z w : ZMod r) :
    discreteCircleKernel r p z {w} =
      (if w = z + 1 then p else 0) + (if w = z - 1 then 1 - p else 0) := by
  change (p • Measure.dirac (z + 1) + (1 - p) • Measure.dirac (z - 1)) {w} = _
  simp [Measure.add_apply, Measure.smul_apply, Set.indicator_apply,
    smul_eq_mul, mul_ite, eq_comm]

/-- Projecting an integer transition row modulo r gives exactly the
circle row at the projected state, independently of the integer lift. -/
theorem integerWalk_map_discreteCircleKernel (r : ℕ) [NeZero r] (p : ℝ≥0∞) (x : ℤ) :
    (integerWalkStepKernel p x).map (fun a : ℤ => (a : ZMod r)) =
      discreteCircleKernel r p (x : ZMod r) := by
  let c := fun a : ℤ => (a : ZMod r)
  have hc : Measurable c := measurable_of_countable _
  change (p • Measure.dirac (x + 1) + (1 - p) • Measure.dirac (x - 1)).map c = _
  rw [Measure.map_add _ _ hc, Measure.map_smul _ hc.aemeasurable, Measure.map_smul _ hc.aemeasurable,
    Measure.map_dirac' hc, Measure.map_dirac' hc]
  change p • Measure.dirac (((x + 1 : ℤ) : ZMod r)) + (1 - p) • Measure.dirac (((x - 1 : ℤ) : ZMod r)) =
    p • Measure.dirac ((x : ZMod r) + 1) + (1 - p) • Measure.dirac ((x : ZMod r) - 1)
  simp

/-- Reducing an original integer walk preserves its pathwise update, the iid
increment family and independence from the initial position. Each projected
increment has precisely the circle step law at zero. -/
theorem integerWalk_reduced_modulo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℕ) [NeZero r] (p : ℝ≥0∞) (X D : ℕ → Ω → ℤ)
    (hi : iIndepFun D P) (h0 : IndepFun (X 0) (fun ω n => D n ω) P)
    (hD : ∀ n, HasLaw (D n) (integerWalkStepKernel p 0) P)
    (hstep : ∀ n, ∀ᵐ ω ∂P, X (n+1) ω = X n ω + D n ω) :
    let Y := fun n ω => (X n ω : ZMod r)
    let A := fun n ω => (D n ω : ZMod r)
    (∀ᵐ ω ∂P, ∀ n, Y (n+1) ω = Y n ω + A n ω) ∧
    iIndepFun A P ∧ IndepFun (Y 0) (fun ω n => A n ω) P ∧
    ∀ n, HasLaw (A n) (discreteCircleKernel r p 0) P := by
  let c := fun a : ℤ => (a : ZMod r)
  have hc : Measurable c := measurable_of_countable _
  have hseq : Measurable (fun (u : ℕ → ℤ) n => c (u n)) := Measurable.of_eval fun n =>
    hc.comp (measurable_pi_apply n)
  refine ⟨?_, hi.comp (fun _ => c) (fun _ => hc), h0.comp hc hseq, ?_⟩
  · filter_upwards [ae_all_iff.mpr hstep] with ω h n
    exact_mod_cast congrArg c (h n)
  · intro n
    have hl : HasLaw c (discreteCircleKernel r p 0) (integerWalkStepKernel p 0) :=
      ⟨hc.aemeasurable, by simpa [c] using integerWalk_map_discreteCircleKernel r p 0⟩
    exact hl.comp (hD n)

/-- A circle walk exists for each initial law. The sample consists of
the initial residue and the infinite sequence of independent signed steps. -/
theorem discreteCircleWalk_exists (r : ℕ) [NeZero r] (p : ℝ≥0∞) (hp : p ≤ 1)
    (ν : Measure (ZMod r)) [IsProbabilityMeasure ν] :
    let U := discreteCircleKernel r p 0
    let W := Measure.infinitePi (fun _ : ℕ => U)
    let P := ν.prod W
    ∃ X : ℕ → (ZMod r × (ℕ → ZMod r)) → ZMod r,
      HasLaw (X 0) ν P ∧ (∀ n ω, X (n+1) ω = X n ω + ω.2 n) ∧
      IndepFun (X 0) Prod.snd P ∧ iIndepFun (fun (n : ℕ) ω => ω.2 n) P ∧
      ∀ n : ℕ, HasLaw (fun ω => ω.2 n) U P := by
  let U := discreteCircleKernel r p 0
  let := discreteCircleKernel_markov r p hp
  let W := Measure.infinitePi (fun _ : ℕ => U)
  let P := ν.prod W
  let X (n : ℕ) (ω : ZMod r × (ℕ → ZMod r)) := ω.1 + ∑ j ∈ Finset.range n, ω.2 j
  have hz : X 0 = Prod.fst := by funext ω; simp [X]
  have hs : HasLaw Prod.snd W P := measurePreserving_snd.hasLaw
  have hc (n : ℕ) : HasLaw (fun ω => ω.2 n) U P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => U) n).hasLaw.comp hs
  refine ⟨X, hz ▸ measurePreserving_fst.hasLaw, ?_, hz ▸ indepFun_prod measurable_id measurable_id,
    (iIndepFun_iff_hasLaw_Pi_infinitePi hc measurable_snd.aemeasurable).mpr hs, hc⟩
  intro n ω
  simp [X, Finset.sum_range_succ, add_assoc]

end ProSto.Markov
