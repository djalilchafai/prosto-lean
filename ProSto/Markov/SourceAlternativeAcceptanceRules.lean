import ProSto.Markov.SourceMetropolisAcceptanceAndThinning

/-! Hastings acceptance functions, the Barker row and their free boundary data. -/
noncomputable section
namespace ProSto.Markov

def acceptanceReciprocal (h : ℝ → ℝ) : Prop :=
  (∀ u, 0 ≤ u → h u ∈ Set.Icc 0 1) ∧ ∀ u, 0 < u → h u = u * h u⁻¹

/-- The minimum rule and the Barker rule both solve the functional equation. -/
theorem metropolis_and_barker_acceptance :
    acceptanceReciprocal (fun u => min 1 u) ∧ acceptanceReciprocal (fun u => u / (u+1)) := by
  constructor
  · refine ⟨fun u hu => ⟨le_min zero_le_one hu,min_le_left _ _⟩,fun u hu => ?_⟩
    rw [mul_min_of_nonneg _ _ hu.le,mul_one,mul_inv_cancel₀ hu.ne',min_comm]
  · refine ⟨fun u hu => ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩,fun u hu => ?_⟩
    have hp : 0 < u⁻¹+1 := by positivity
    have hp' : 0 < u+1 := by linarith
    field_simp;ring

/-- Exactly the value at zero and the values on [1,∞) are free. -/
def acceptanceFromBoundary (z : ℝ) (b : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u = 0 then z else if 1 ≤ u then b u else u * b u⁻¹

theorem hastings_acceptance_boundary (z : ℝ) (b : ℝ → ℝ) (hz : z ∈ Set.Icc 0 1)
    (hb : ∀ u, 1 ≤ u → b u ∈ Set.Icc 0 1) :
    acceptanceReciprocal (acceptanceFromBoundary z b) ∧
    acceptanceFromBoundary z b 0 = z ∧ (∀ u, 1 ≤ u → acceptanceFromBoundary z b u = b u) ∧
    ∀ h, acceptanceReciprocal h → h 0 = z → (∀ u, 1 ≤ u → h u = b u) →
      ∀ u, 0 ≤ u → h u = acceptanceFromBoundary z b u := by
  have large u (hu : 1 ≤ u) : acceptanceFromBoundary z b u = b u := by
    simp [acceptanceFromBoundary,ne_of_gt (lt_of_lt_of_le zero_lt_one hu),hu]
  have small u (hu : 0 < u) (hu1 : u < 1) : acceptanceFromBoundary z b u = u*b u⁻¹ := by
    simp [acceptanceFromBoundary,hu.ne',not_le.mpr hu1]
  refine ⟨⟨?_,?_⟩,by simp [acceptanceFromBoundary],large,?_⟩
  · intro u hu
    rcases hu.eq_or_lt with rfl | hu
    · simpa [acceptanceFromBoundary] using hz
    by_cases l : 1 ≤ u
    · rw [large _ l];exact hb _ l
    have j := hb u⁻¹ ((one_le_inv₀ hu).mpr (le_of_not_ge l))
    rw [small _ hu (lt_of_not_ge l)]
    exact ⟨mul_nonneg hu.le j.1,(mul_le_of_le_one_right hu.le j.2).trans (le_of_not_ge l)⟩
  · intro u hu
    rcases lt_trichotomy u 1 with l | rfl | l
    · rw [small _ hu l,large _ ((one_le_inv₀ hu).mpr l.le)]
    · simp
    · rw [large _ l.le,small _ (inv_pos.mpr hu) ((inv_lt_one₀ hu).mpr l),inv_inv,←mul_assoc,
        mul_inv_cancel₀ hu.ne',one_mul]
  · intro h hh atZero atLarge u hu
    rcases hu.eq_or_lt with rfl | hu
    · simpa [acceptanceFromBoundary] using atZero
    by_cases l : 1 ≤ u
    · rw [large _ l,atLarge _ l]
    · rw [small _ hu (lt_of_not_ge l),hh.2 _ hu,atLarge _ ((one_le_inv₀ hu).mpr (le_of_not_ge l))]

/-- Imposing the reciprocal equation at the totalized inverse of zero would
force h(0)=0. The positive-ratio rule allows every admissible value there. -/
theorem hastings_zero_ratio_qualification (h : ℝ → ℝ) :
    (h 0 = 0 * h (0 : ℝ)⁻¹ ↔ h 0 = 0) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 1, ∃ g, acceptanceReciprocal g ∧ g 0 = z) := by
  refine ⟨by simp,fun z hz => ?_⟩
  have ext := hastings_acceptance_boundary z (fun _ => 1) hz (fun _ _ => ⟨zero_le_one,le_rfl⟩)
  exact ⟨_,ext.1,ext.2.1⟩

theorem hastings_alternative_proposal_rows {E : Type*} [DecidableEq E]
    (m : E → ℝ) (R : E → E → ℝ) (hm : ∀ x, 0 < m x) (nr : ∀ x y, 0 ≤ R x y)
    (rows : ∀ x, HasSum (R x) 1) (symm : ∀ x y, R x y = 0 ↔ R y x = 0)
    (h : ℝ → ℝ) (rule : acceptanceReciprocal h) :
    let β := fun x y => m x * R x y
    let A := fun x y => h (β y x / β x y)
    let reject := fun x y => R x y * (1-A x y)
    let K := fun x y => R x y * A x y + if y=x then ∑' z, reject x z else 0
    (∀ x y, A x y ∈ Set.Icc 0 1) ∧ (∀ x, HasSum (K x) 1) ∧
    (∀ x y, 0 ≤ K x y) ∧ (∀ x y, β x y * A x y = β y x * A y x) ∧
    (∀ x y, m x * K x y = m y * K y x) ∧
    (∀ x y, x ≠ y → K x y = R x y * A x y) := by
  intro β A reject K
  have nonβ x y : 0 ≤ β x y := mul_nonneg (hm x).le (nr x y)
  have bound x y := rule.1 (β y x / β x y) (div_nonneg (nonβ y x) (nonβ x y))
  have rejectPos x y : 0 ≤ reject x y := mul_nonneg (nr x y) (sub_nonneg.mpr (bound x y).2)
  have sumAcc x : Summable (fun y => R x y * A x y) :=
    .of_nonneg_of_le (fun y => mul_nonneg (nr x y) (bound x y).1)
      (fun y => mul_le_of_le_one_right (nr x y) (bound x y).2) (rows x).summable
  have sumRej x : Summable (reject x) :=
    .of_nonneg_of_le (rejectPos x)
      (fun y => mul_le_of_le_one_right (nr x y) (sub_le_self _ (bound x y).1)) (rows x).summable
  have flows (x y) : β x y * A x y = β y x * A y x := by
    by_cases z : R x y = 0
    · simp [β,z,(symm x y).mp z]
    have px : 0 < β x y := mul_pos (hm x) (lt_of_le_of_ne (nr x y) (Ne.symm z))
    have py : 0 < β y x := mul_pos (hm y) (lt_of_le_of_ne (nr y x) (Ne.symm (mt (symm x y).mpr z)))
    change β x y * h (β y x / β x y) = _
    rw [rule.2 _ (div_pos py px),inv_div,←mul_assoc]
    change β x y * (β y x / β x y) * h (β x y / β y x) = β y x * h (β x y / β y x)
    field_simp
  refine ⟨bound,?_,?_,flows,?_,?_⟩
  · intro x
    have full : (∑' y, R x y * A x y) + ∑' y, reject x y = 1 := by
      rw [←(sumAcc x).tsum_add (sumRej x),←(rows x).tsum_eq]
      apply tsum_congr;intro y;dsimp [reject];ring
    exact full ▸ (sumAcc x).hasSum.add (hasSum_ite_eq x _)
  · intro x y
    apply add_nonneg (mul_nonneg (nr x y) (bound x y).1)
    split <;> first | exact le_rfl | exact tsum_nonneg (rejectPos x)
  · intro x y
    by_cases e : x = y
    · rw [e]
    · simpa [K,e,Ne.symm e,β,mul_assoc] using flows x y
  · intro x y e; simp [K,Ne.symm e]
end ProSto.Markov
