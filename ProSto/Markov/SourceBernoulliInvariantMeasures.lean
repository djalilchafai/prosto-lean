import ProSto.Markov.SourceInvariantMeasureEquilibrium
import ProSto.Markov.BernoulliTransientClassesSource
import ProSto.Markov.SourceBernoulliReturnExample

/-! Invariant measures of the Bernoulli walk on the natural numbers,
French lines 1673–1679, including the archived p=1 qualification. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem bernoulli_mass_column (p : ℝ) (v : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑' x, sourceBernoulliKernel p x n * v x) =
      ENNReal.ofReal (1-p) * v n + (if n=0 then 0 else ENNReal.ofReal p * v (n-1)) := by
  simp only [sourceBernoulliKernel,add_mul,ite_mul,zero_mul,ENNReal.tsum_add,tsum_ite_eq]
  cases n with
  | zero => simp
  | succ n => simp

theorem bernoulli_invariant_column_recurrence (p : ℝ) (hp : p ∈ Icc 0 1)
    (μ : Measure ℕ) (hm : μ ≠ 0) (hf : ∀ x : ℕ, μ {x} ≠ ⊤) :
    chapterInvariantMeasure (sourceBernoulliKernel p) μ ↔
      (μ {0}).toReal = (1-p)*(μ {0}).toReal ∧ ∀ n : ℕ,
        (μ {n+1}).toReal = (1-p)*(μ {n+1}).toReal + p*(μ {n}).toReal := by
  let v := fun x : ℕ => μ {x}
  have trunc (x : ℕ) : ENNReal.ofReal (1-p)*v x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf x)
  have freshly (x : ℕ) : ENNReal.ofReal p*v x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf x)
  have recE : chapterInvariantMeasure (sourceBernoulliKernel p) μ ↔
      v 0 = ENNReal.ofReal (1-p)*v 0 ∧ ∀ n, v (n+1) = ENNReal.ofReal (1-p)*v (n+1)+ENNReal.ofReal p*v n := by
    constructor
    · intro h
      have hh (y : ℕ) := (bernoulli_mass_column p v y).symm.trans (h.2.2 y)
      exact ⟨by simpa using (hh 0).symm,fun n => by simpa using (hh (n+1)).symm⟩
    · rintro ⟨h0,hs⟩
      refine ⟨hm,hf,fun y => ?_⟩
      change (∑' x, sourceBernoulliKernel p x y * v x) = v y
      rw [bernoulli_mass_column]
      cases y with
      | zero => simpa using h0.symm
      | succ n => simpa using (hs n).symm
  rw [recE,←ENNReal.toReal_eq_toReal_iff' (hf 0) (trunc 0)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  rw [←ENNReal.toReal_eq_toReal_iff' (hf (n+1)) (ENNReal.add_ne_top.mpr ⟨trunc _,freshly _⟩),
    ENNReal.toReal_add (trunc _) (freshly _),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

theorem bernoulli_invariant_classification (p : ℝ) (hp : p ∈ Icc 0 1) :
    (0 < p → (¬ ∃ μ : Measure ℕ, chapterInvariantMeasure (sourceBernoulliKernel p) μ) ∧
      ∀ n : ℕ, sourceCommunicationClass (sourceBernoulliKernel p) n = {n} ∧
        sourceIsTransientClass (sourceBernoulliKernel p) (sourceBernoulliKernel_rows p hp.1 hp.2) {n}) ∧
    (p=0 → ∀ μ : Measure ℕ, μ ≠ 0 → (∀ n : ℕ, μ {n} ≠ ⊤) →
      chapterInvariantMeasure (sourceBernoulliKernel p) μ) := by
  constructor
  · intro hpos
    refine ⟨?_,fun n => (bernoulli_positive_return_and_transient_class p hpos hp.2 n).2.2.2⟩
    rintro ⟨μ,hi⟩
    have ⟨h0,hs⟩ := (bernoulli_invariant_column_recurrence p hp μ hi.1 hi.2.1).mp hi
    have hz (n : ℕ) : (μ {n}).toReal = 0 := by
      induction n with
      | zero => nlinarith [ENNReal.toReal_nonneg (a := μ {0})]
      | succ n ih =>
        have hn := hs n
        rw [ih,mul_zero,add_zero] at hn
        nlinarith [ENNReal.toReal_nonneg (a := μ {n+1})]
    apply hi.1
    exact Measure.ext_of_singleton fun n => ((ENNReal.toReal_eq_zero_iff _).mp (hz n)).resolve_right (hi.2.1 n)
  · rintro rfl μ hm hf
    apply (bernoulli_invariant_column_recurrence _ hp μ hm hf).mpr
    simp

/-- At p=1 the printed archived implication about every invariant measure
is vacuous under the source nonzero convention. Counting measure, despite
its constant singleton weights, is not invariant at this parameter. -/
theorem archived_bernoulli_one_constant_weight :
    (∀ μ : Measure ℕ, chapterInvariantMeasure (sourceBernoulliKernel 1) μ →
      ∃ c : ℝ≥0∞, ∀ n : ℕ, μ {n} = c) ∧
    (∀ n : ℕ, (Measure.count : Measure ℕ) {n} = 1) ∧
    ¬ chapterInvariantMeasure (sourceBernoulliKernel 1) (Measure.count : Measure ℕ) := by
  have h := (bernoulli_invariant_classification 1 (by constructor <;> norm_num)).1 one_pos |>.1
  exact ⟨fun μ hi => (h ⟨μ,hi⟩).elim, fun _ => by simp, fun hi => h ⟨_,hi⟩⟩

end ProSto.Markov
