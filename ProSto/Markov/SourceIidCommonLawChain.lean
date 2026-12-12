import ProSto.Markov.FiniteAndIidPositiveRecurrence
import ProSto.Markov.SourceMarkovProcessLawTransfer
import ProSto.Markov.PositiveEdgeEmpiricalFrequencies
import ProSto.Markov.SourceKernelFinitePathSums
import ProSto.Markov.SourceCommunicationRecurrence
import Mathlib.Probability.Independence.Basic

/-! IID sequences with full support in the Markov chapter, lines 1015–1025. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ProSto.Markov

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [Countable E] [MeasurableSingletonClass E]

/-- The source full-support masses are the actual atoms of every coordinate and sum to one. -/
theorem iid_common_law_atoms (P : Measure Ω) (μ : Measure E) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → E) (hm : ∀ n, Measurable (X n)) (hl : ∀ n, HasLaw (X n) μ P)
    (hpos : ∀ x : E, 0 < μ {x}) :
    (∑' x, μ {x}) = 1 ∧ ∀ n x, P {ω | X n ω = x} = μ {x} ∧ 0 < P {ω | X n ω = x} := by
  classical
  refine ⟨probabilityMeasure_atom_sum μ inferInstance, fun n x => ?_⟩
  have h : P {ω | X n ω = x} = μ {x} := by
    change P (X n ⁻¹' {x}) = _
    rw [← Measure.map_apply (hm n) (measurableSet_singleton x), (hl n).map_eq]
  exact ⟨h, h ▸ hpos x⟩

/-- An iid sequence on its given space is a homogeneous chain with the common
law as initial distribution and every row of the transition matrix. -/
theorem iid_common_law_original_chain (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ] (X : ℕ → Ω → E)
    (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P) (hl : ∀ n, HasLaw (X n) μ P) :
    ∃ S : SourceMarkovProcess Ω E, S.measure = P ∧ S.trajectory = (fun ω n => X n ω) ∧
      S.initialLaw = (fun x => μ {x}) ∧ S.transition = iidProbabilityKernel (fun x => μ {x}) := by
  classical
  have atom (n : ℕ) (x : E) : P (X n ⁻¹' {x}) = μ {x} := by
    rw [← Measure.map_apply (hm n) (measurableSet_singleton x), (hl n).map_eq]
  let S := sourceMarkovProcess_of_markov_condition X hm P inferInstance (fun x => μ {x})
    (probabilityMeasure_atom_sum μ inferInstance) (iidProbabilityKernel (fun x => μ {x}))
    (iidProbabilityKernel_row_sum _ (probabilityMeasure_atom_sum μ inferInstance)) (atom 0)
    (fun n a y hpos => by
      let R := Finset.range (n+1)
      let J : Finset ℕ := {n+1}
      let past (u : R → E) (i : Fin (n+1)) := u ⟨i, Finset.mem_range.mpr i.isLt⟩
      have mp : Measurable past := measurable_pi_iff.mpr fun i => measurable_pi_apply _
      let j : J := ⟨n+1, Finset.mem_singleton_self _⟩
      have h := (hi.indepFun_finset R J (by simp [R,J]) hm).comp mp (measurable_pi_apply j)
      have hi' : IndepFun (fun ω (i : Fin (n+1)) => X i ω) (X (n+1)) P := h
      have he := hi'.measure_inter_preimage_eq_mul {a} {y}
        (measurableSet_singleton a) (measurableSet_singleton y)
      rw [atom] at he
      simp only [Set.preimage, Set.mem_singleton_iff,
        funext_iff] at he
      change P {ω | (∀ i : Fin (n+1), X i ω = a i) ∧ X (n+1) ω = y} = _ at he
      rw [he, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]
      rfl)
  exact ⟨S, rfl, rfl, rfl, rfl⟩

variable [DecidableEq E]

omit [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E] in
/-- Every ordered pair has a strictly positive one-step transition. -/
theorem iid_common_law_irreducible (p : E → ℝ≥0∞) (hpos : ∀ y, 0 < p y) :
    (∀ x y, 0 < iidProbabilityKernel p x y) ∧
    ∀ x y, sourceKernelLeads (iidProbabilityKernel p) x y :=
  ⟨fun _ y => hpos y, iidProbabilityKernel_irreducible p hpos⟩

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Positive powers have the common row. The zeroth diagonal term is one;
the positive-time tail and the constant series both diverge. -/
theorem iid_common_law_powers_green (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1)
    (hpos : ∀ y, 0 < p y) :
    (∀ n : ℕ, 0 < n → ∀ x y, countableKernelPower (iidProbabilityKernel p) n x y = p y) ∧
    ∀ x, kernelGreenPotential (iidProbabilityKernel p) x x = (∑' _ : ℕ, p x) ∧
      (∑' _ : ℕ, p x) = ⊤ := by
  have power (n : ℕ) (x y : E) : countableKernelPower (iidProbabilityKernel p) (n+1) x y = p y := by
    change (∑' z, countableKernelPower (iidProbabilityKernel p) n x z * p y) = p y
    rw [ENNReal.tsum_mul_right, sourceKernelPower_row_sum _ (iidProbabilityKernel_row_sum _ hs), one_mul]
  refine ⟨fun n hn => ?_, fun x => ?_⟩
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact power n
  · have h := ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (hpos x).ne'
    refine ⟨?_, h⟩
    change (∑' n, countableKernelPower (iidProbabilityKernel p) n x x) = _
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp_rw [power]
    rw [h, add_top]

/-- The full-support iid probability kernel is irreducible and every state
is recurrent in the canonical chain started at that state. -/
theorem iid_common_law_recurrent (p : E → ℝ≥0∞) (hs : ∑' y, p y = 1)
    (hpos : ∀ y, 0 < p y) :
    (∀ x y, sourceKernelLeads (iidProbabilityKernel p) x y) ∧
    ∀ x, sourceStateRecurrent (iidProbabilityKernel p) (iidProbabilityKernel_row_sum _ hs) x := by
  refine ⟨(iid_common_law_irreducible p hpos).2, fun x => (sourceStateRecurrent_iff_green _ _ x).2 ?_⟩
  exact (iid_common_law_powers_green p hs hpos).2 x |>.1.trans ((iid_common_law_powers_green p hs hpos).2 x).2

end ProSto.Markov
