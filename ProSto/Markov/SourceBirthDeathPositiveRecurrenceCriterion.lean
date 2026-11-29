import ProSto.Markov.SourcePositiveNullInvariantMeasures
import ProSto.Markov.NaturalPositivePaths
import ProSto.Markov.ReversibleWeightAlgebra

/-! A recurrence criterion for state-dependent birth–death chains with
arbitrary holding probabilities, French Markov lines 2000–2002. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The standard birth–death weight, normalized to have root mass one. -/
def birthDeathProductWeight (K : ℕ → ℕ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, K i (i+1) / K (i+1) i

theorem birth_death_product_recurrence_criterion (K : ℕ → ℕ → ℝ≥0∞)
    (hr : ∀ i,∑' j,K i j=1) (hu : ∀ i,0<K i (i+1)) (hd : ∀ i,0<K (i+1) i)
    (hnear : ∀ i j : ℕ, (i + 1 < j ∨ j + 1 < i) → K i j = 0) :
    let w := birthDeathProductWeight K
    let μ := Measure.sum (fun n => w n • Measure.dirac n)
    (∀ n,0<w n ∧ w n≠⊤ ∧ μ {n}=w n) ∧ w 0=1 ∧
    SourceDetailedBalance w K ∧ chapterInvariantMeasure K μ ∧ (μ univ = ∑' n,w n) ∧
    (∀ x,(chapterPositiveRecurrent K hr x ↔ (∑' n,w n)<⊤)) ∧
    ((∑' n,w n)<⊤ → IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧ chapterInvariantMeasure K ((μ univ)⁻¹ • μ)) := by
  intro w μ
  have finite (i j : ℕ) : K i j≠⊤ := ((ENNReal.le_tsum j).trans_lt ((hr i).trans_lt ENNReal.one_lt_top)).ne
  have step (n : ℕ) : w (n+1)=w n*(K n (n+1)/K (n+1) n) := Finset.prod_range_succ _ n
  have weights (n : ℕ) : 0<w n ∧ w n≠⊤ := by
    induction n with
    | zero => simp [w,birthDeathProductWeight]
    | succ n ih =>
      rw [step,div_eq_mul_inv]
      exact ⟨ENNReal.mul_pos ih.1.ne' (ENNReal.mul_pos (hu n).ne' (ENNReal.inv_ne_zero.mpr (finite _ _))).ne',
        ENNReal.mul_ne_top ih.2 (ENNReal.mul_ne_top (finite _ _) (ENNReal.inv_ne_top.mpr (hd n).ne'))⟩
  have edge (n : ℕ) : w n*K n (n+1)=w (n+1)*K (n+1) n := by
    rw [step,div_eq_mul_inv,mul_assoc,mul_assoc,ENNReal.inv_mul_cancel (hd n).ne' (finite _ _),mul_one]
  have db : SourceDetailedBalance w K := by
    intro i j
    rcases lt_trichotomy i j with h|h|h
    · by_cases h₁ : j=i+1
      · exact h₁ ▸ edge i
      · rw [hnear i j (Or.inl (by omega)),hnear j i (Or.inr (by omega)),mul_zero,mul_zero]
    · subst j; rfl
    · by_cases h₁ : i=j+1
      · exact h₁ ▸ (edge j).symm
      · rw [hnear i j (Or.inr (by omega)),hnear j i (Or.inl (by omega)),mul_zero,mul_zero]
  have atoms (n : ℕ) : μ {n}=w n := Measure.sum_smul_dirac_singleton
  have hμ : chapterInvariantMeasure K μ := by
    refine ⟨?_,fun n => (atoms n).trans_ne (weights n).2,?_⟩
    · intro hz
      have hh := atoms 0
      simp [hz,w,birthDeathProductWeight] at hh
    · simpa only [atoms] using source_reversible_implies_invariant w K hr db
  have mass : μ univ=∑' n,w n := by simp [μ,Measure.sum_apply]
  have hi := naturalNearestNeighbor_irreducible K hu hd
  have normLaw (hf : (∑' n,w n)<⊤) := finite_invariant_measure_normalization K μ hμ (mass.trans_ne hf.ne)
  refine ⟨fun n => ⟨(weights n).1,(weights n).2,atoms n⟩,by simp [w,birthDeathProductWeight],db,hμ,mass,fun x => ⟨?_,?_⟩,normLaw⟩
  · intro hx
    have rec0 := hx.1
    have recAll (y : ℕ) := (sourceStateRecurrent_iff_actual_return K hr y).mp (sourceStateRecurrent_of_leads K hr rec0 (hi x y))
    rcases (positive_null_invariant_measure_dichotomy K hr hi recAll x).2 with h|h
    · exact mass ▸ h.2.1 μ hμ
    · exact (hx.2.ne (h.1 x).2).elim
  · intro hf
    letI := (normLaw hf).1
    exact original_invariant_law_implies_positive_recurrence K hr hi _ (normLaw hf).2 x

end ProSto.Markov
