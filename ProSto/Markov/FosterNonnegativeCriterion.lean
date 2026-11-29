import ProSto.Markov.FosterPositiveHitFirstStep

/-! `foster`: the normalized nonnegative potential yields finite actual
positive F-hit means, then the original finite-set criterion applies. The
strict-drift inequality and finite rows on F are the source hypotheses after
its explicit constant-shift reduction. -/
open MeasureTheory Classical
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Nonnegative version of the original Foster criterion, with all row
expectations retained as genuine extended sums. -/
theorem foster_nonnegative_source_theorem
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (hirr : ∀ x y : E,∃ n : ℕ,0<n ∧ 0<countableKernelPower K n x y)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty)
    (V : E → ℝ≥0) (eps : ℝ) (heps : 0<eps)
    (hfinite : ∀ x∈F,(∑' y,K x y*(V y : ℝ≥0∞))<⊤)
    (hdrift : ∀ x∉F,ENNReal.ofReal eps+(∑' y,K x y*(V y : ℝ≥0∞))≤(V x : ℝ≥0∞)) :
    CanonicalKernelRecurrent K hK ∧ ∀ x : E,canonicalMeanReturnTime K hK x<⊤ := by
  let C : ℝ≥0∞ := (ENNReal.ofReal eps)⁻¹
  let W : E → ℝ≥0∞ := fun x => C*(V x : ℝ≥0∞)
  have he0 : ENNReal.ofReal eps≠0 := (ENNReal.ofReal_pos.mpr heps).ne'
  have hC : C<⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr heps)
  have hcancel : C*ENNReal.ofReal eps=1 := ENNReal.inv_mul_cancel he0 ENNReal.ofReal_ne_top
  have hrow (x : E) : (∑' y,K x y*W y)=C*(∑' y,K x y*(V y : ℝ≥0∞)) := by
    calc
      _=∑' y,C*(K x y*(V y : ℝ≥0∞)) := by
        apply tsum_congr
        intro y
        dsimp [W]
        ring
      _=_ := ENNReal.tsum_mul_left
  have hW : ∀ x∉F,1+(∑' y,K x y*W y)≤W x := by
    intro x hx
    have h := mul_le_mul_of_nonneg_left (hdrift x hx) (show 0≤C from bot_le)
    rw [mul_add,hcancel,← hrow] at h
    exact h
  apply critrecpos_full_source_theorem K hK hirr F hF hne
  intro x hx
  have hbound : canonicalMeanPositiveSetHit K hK F x≤1+(∑' y,K x y*W y) := by
    rw [canonicalMeanPositiveSetHit_firstStep]
    apply add_le_add le_rfl
    exact ENNReal.tsum_le_tsum fun y =>
      mul_le_mul_of_nonneg_left (foster_sourceFirstHitMean_le K hK F W hW y) bot_le
  apply hbound.trans_lt
  apply ENNReal.add_lt_top.mpr
  refine ⟨ENNReal.one_lt_top,?_⟩
  rw [hrow]
  exact ENNReal.mul_lt_top hC (hfinite x hx)

end ProSto.Markov
