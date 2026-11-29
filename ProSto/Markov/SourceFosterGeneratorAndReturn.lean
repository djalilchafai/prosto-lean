import ProSto.Markov.FosterFullSourceTheorem

/-! Drift in generator form and the finite-set return estimate used in Foster's proof. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

private theorem extended_drift_iff (u : EReal) (v ε : ℝ) :
    u ≤ ((v - ε : ℝ) : EReal) ↔ u - v ≤ ((-ε : ℝ) : EReal) := by
  cases u using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | top => simp [sub_eq_add_neg]
  | coe u => rw [← EReal.coe_sub]; simp only [EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith

/-- The original extended row averages give the generator P−I, including rows
of infinite expectation. On the complement of F the same epsilon works throughout. -/
theorem foster_generator_uniform_strict_drift {E : Type*} [Countable E]
    (K : E → E → ℝ≥0∞) (F : Set E) (V : E → ℝ) (b ε : ℝ) (hε : 0 < ε) :
    let PV := sourceFosterExtendedAverage K V b
    let L := fun x => PV x - (V x : EReal)
    ((∀ x ∉ F, PV x ≤ ((V x - ε : ℝ) : EReal)) ↔
       ∀ x ∉ F, L x ≤ ((-ε : ℝ) : EReal)) ∧
    ((∀ x ∉ F, L x ≤ ((-ε : ℝ) : EReal)) →
       ∀ x ∉ F, PV x < (V x : EReal) ∧ L x < 0) := by
  intro PV L
  refine ⟨⟨fun h x hx => (extended_drift_iff _ _ _).mp (h x hx),
    fun h x hx => (extended_drift_iff _ _ _).mpr (h x hx)⟩, ?_⟩
  intro h x hx
  exact ⟨((extended_drift_iff _ _ _).mpr (h x hx)).trans_lt
    (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)),
    (h x hx).trans_lt (by exact_mod_cast neg_lt_zero.mpr hε)⟩

variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The intermediate estimate is obtained from the drift, before applying the
finite-set return criterion. The positive entrance counts at least the first step. -/
theorem foster_first_positive_entrance_method (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ a b : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n a b)
    (F : Set E) (hF : F.Finite) (hne : F.Nonempty) (V : E → ℝ)
    (b ε : ℝ) (hlower : ∀ x, b ≤ V x) (hε : 0 < ε)
    (hfinite : ∀ x ∈ F, sourceFosterExtendedAverage K V b x < ⊤)
    (hdrift : ∀ x ∉ F, sourceFosterExtendedAverage K V b x ≤ ((V x - ε : ℝ) : EReal)) :
    (∀ x ∈ F, canonicalMeanPositiveSetHit K hK F x < ⊤) ∧
    CanonicalKernelRecurrent K hK ∧ ∀ x, canonicalMeanReturnTime K hK x < ⊤ := by
  let c := (ENNReal.ofReal ε)⁻¹
  let W := fun x => c * ENNReal.ofReal (V x - b)
  have hc : c < ⊤ := ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hε)
  have hcancel : c * ENNReal.ofReal ε = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  have hrow (x) : ∑' y, K x y * W y = c * sourceFosterCenteredAverage K V b x := by
    rw [sourceFosterCenteredAverage, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro y
    dsimp [W]
    ring
  have hW (x) (hx : x ∉ F) : 1 + (∑' y, K x y * W y) ≤ W x := by
    have h := mul_le_mul_of_nonneg_left (sourceFoster_centered_drift K V b ε hε x (hdrift x hx))
      (show 0 ≤ c from bot_le)
    rwa [mul_add,hcancel,← hrow] at h
  have hhit (x) (hx : x ∈ F) : canonicalMeanPositiveSetHit K hK F x < ⊤ := by
    rw [canonicalMeanPositiveSetHit_firstStep]
    refine (add_le_add le_rfl (ENNReal.tsum_le_tsum fun y =>
      mul_le_mul_of_nonneg_left (foster_sourceFirstHitMean_le K hK F W hW y) (show 0 ≤ K x y from bot_le))).trans_lt ?_
    rw [hrow]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,ENNReal.mul_lt_top hc
      (sourceFosterCenteredAverage_lt_top_of_extended_lt_top K V b x (hfinite x hx))⟩
  exact ⟨hhit,critrecpos_full_source_theorem K hK hirr F hF hne hhit⟩

end ProSto.Markov
