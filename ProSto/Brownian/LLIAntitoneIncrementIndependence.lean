import Mathlib
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! The independent Brownian increments on decreasing geometric intervals in
source LLIMB. Derive reversal of ordered finite increment families, then the
countable antitone sequence result. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace ProSto.Brownian

lemma lli_indep_increments_orderDual {T Ω : Type*} [Preorder T] [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : HasIndepIncrements X P) :
    HasIndepIncrements (T := OrderDual T) X P := by
  intro n t ht
  let u : Fin (n+1) → T := fun i => t i.rev
  have hu : Monotone u := by
    intro i j hij
    exact ht (Fin.rev_le_rev.mpr hij)
  have hi := hX n u hu
  have hr := iIndepFun.precomp (g := Fin.rev) Fin.rev_injective hi
  have hn := hr.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  convert hn using 1
  funext i ω
  simp only [u, Function.comp_def, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  ring

/-- Every antitone time sequence gives independent reversed increments. -/
theorem lli_antitone_increments_independent {T Ω : Type*} [Preorder T] [MeasurableSpace Ω]
    {P : Measure Ω} {X : T → Ω → ℝ} (hX : HasIndepIncrements X P)
    (u : ℕ → T) (hu : Antitone u) :
    iIndepFun (fun n ω => X (u n) ω-X (u (n+1)) ω) P := by
  have hh := (lli_indep_increments_orderDual hX).nat (t := u) hu
  have hn := hh.comp (fun _ => Neg.neg) (fun _ => measurable_neg)
  convert hn using 1
  funext n ω
  simp only [Function.comp_def]
  ring
end ProSto.Brownian
