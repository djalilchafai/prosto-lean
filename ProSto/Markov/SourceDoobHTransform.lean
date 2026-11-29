import ProSto.Markov.SourceClosedSetAbsorbingState

/-! Doob's harmonic transform on the positive support of h,
French Markov lines 1542–1546. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The literal transformed row on E_h is a probability distribution.
Extending the transform by an absorbing row outside E_h gives an ambient
chain whose genuine path law stays in E_h whenever it starts there. -/
theorem doob_h_transform_stochastic_and_no_exit {E : Type*} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (h : E → ℝ) (hn : ∀ x, 0 ≤ h x)
    (harm : ∀ x, (∑' y, K x y * h y) = h x) :
    let A := {x | 0 < h x}
    let Q := fun x y : A => K x y * h y / h x
    let L := fun x y : E => if 0 < h x then ENNReal.ofReal (K x y * h y / h x)
      else if y=x then 1 else 0
    A = {x | h x ≠ 0} ∧ (∀ x, ∑' y, K x y = 1) ∧
      (∀ x y : A, 0 ≤ Q x y) ∧ (∀ x : A, HasSum (Q x) 1) ∧
      (∀ x y : A, L x y = ENNReal.ofReal (Q x y)) ∧
      ∃ hL : ∀ x, ∑' y, L x y = 1,
        (∀ x ∈ A, ∀ y ∉ A, L x y = 0) ∧
        ∀ x ∈ A, ∀ᵐ ω ∂(canonicalSourceLawFrom L hL x).measure, ∀ n, ω n ∈ A := by
  classical
  intro A Q L
  have pos (x y : E) : 0 ≤ K x y * h y / h x := div_nonneg (mul_nonneg (hK x y) (hn _)) (hn _)
  have hsum (x : E) (hx : x ∈ A) : HasSum (fun y => K x y * h y / h x) 1 := by
    have hp : 0 < h x := hx
    have hs : Summable (fun y => K x y * h y) := by
      by_contra hns
      exact hp.ne' ((harm x).symm.trans (tsum_eq_zero_of_not_summable hns))
    have he : HasSum (fun y => K x y * h y) (h x) := (harm x) ▸ hs.hasSum
    simpa [hp.ne'] using he.div_const (h x)
  have hz (x : E) {y : E} (hy : y ∉ A) : K x y * h y / h x = 0 := by
    have he : h y = 0 := le_antisymm (not_lt.mp hy) (hn y)
    simp [he]
  have hsub (x : A) : HasSum (Q x) 1 := by
    exact (hasSum_subtype_iff_of_support_subset (s:=A)
      (f:=fun y => K x y * h y / h x) (by intro y hy; by_contra hn; exact hy (hz x hn))).mpr
      (hsum x x.prop)
  have hL (x : E) : ∑' y, L x y = 1 := by
    by_cases hx : 0 < h x
    · simp only [L,hx,ite_true]
      rw [← ENNReal.ofReal_tsum_of_nonneg (pos x) (hsum x hx).summable,(hsum x hx).tsum_eq]
      norm_num
    · simp [L,hx]
  have no (x : E) (hx : x ∈ A) (y : E) (hy : y ∉ A) : L x y = 0 := by
    simp [L,show 0 < h x from hx,hz x hy]
  refine ⟨Set.ext (fun x => (hn x).lt_iff_ne'),fun x => (hrow x).tsum_eq,
    fun x y => pos x y,hsub,fun x y => by simp [L,Q,show 0 < h x from x.prop],hL,no,?_⟩
  exact (sourceClosedSet_iff_canonical_absorbing_source L hL A).mp ((closedSet_iff_no_exit_edge L hL A).mpr no)

end ProSto.Markov
