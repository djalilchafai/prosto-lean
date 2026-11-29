import ProSto.Markov.CountableKernelLawAction

/-!
# The full countable-space source Markov contraction lemma

Source: `ch-markov.tex:contraction-markov`, statement and bounded-test proof.
The distance is the source supremum over all sets, with its exact one-half
functional normalization supplied by the source appendix duality theorem.
The Markov average preserves [-1,1], and the actual countable Fubini pairing
identity transfers the source test estimate through the stochastic kernel.
-/
noncomputable section
namespace ProSto.Markov
open ProSto.Appendices

theorem source_summable_mul_unit_test
    {E : Type*} (ν f : E → ℝ) (hs : Summable ν) (hf : ∀ x, |f x| ≤ 1) :
    Summable (fun x => ν x * f x) := by
  apply Summable.of_norm_bounded hs.abs
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans_eq (mul_one _)

/-- The source variational bound on every [-1,1]-valued test. -/
theorem source_countablePairing_difference_bound
    {E : Type*} (μ ν f : E → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1)
    (hf : ∀ x, |f x| ≤ 1) :
    |countablePairing μ f - countablePairing ν f| ≤ ∑' x, |μ x - ν x| := by
  have hμf := source_summable_mul_unit_test μ f hμ.summable hf
  have hνf := source_summable_mul_unit_test ν f hν.summable hf
  have hd := hμ.summable.sub hν.summable
  have hdf := source_summable_mul_unit_test (fun x => μ x - ν x) f hd hf
  have he : countablePairing μ f - countablePairing ν f =
      ∑' x, (μ x - ν x) * f x := by
    unfold countablePairing
    rw [← Summable.tsum_sub hμf hνf]
    apply tsum_congr
    intro x
    ring
  rw [he]
  calc
    |∑' x, (μ x - ν x) * f x| ≤ ∑' x, ‖(μ x - ν x) * f x‖ :=
      norm_tsum_le_tsum_norm hdf.norm
    _ ≤ ∑' x, |μ x - ν x| := by
      apply Summable.tsum_le_tsum _ hdf.norm hd.abs
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans_eq (mul_one _)

/-- The full first inequality in the source's normalized set-supremum distance. -/
theorem source_markov_totalVariation_contraction
    {E : Type*} [Countable E] (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (μ ν : E → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1)
    (hμpos : ∀ x, 0 ≤ μ x) (hνpos : ∀ x, 0 ≤ ν x) :
    setSupTotalVariation (sourceKernelLawAction K μ) (sourceKernelLawAction K ν) ≤
      setSupTotalVariation μ ν := by
  classical
  have hμ' := (sourceKernelLawAction_probability K μ hK hrow hμ hμpos).1
  have hν' := (sourceKernelLawAction_probability K ν hK hrow hν hνpos).1
  let f := setSignFunction {x | sourceKernelLawAction K μ x ≥ sourceKernelLawAction K ν x}
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    dsimp [f, setSignFunction]
    split_ifs <;> norm_num
  have hstar := (boundedPairingSup_eq_l1_and_attained
    (sourceKernelLawAction K μ) (sourceKernelLawAction K ν) hμ' hν').2
  have hbound : (∑' x, |sourceKernelLawAction K μ x - sourceKernelLawAction K ν x|) ≤
      ∑' x, |μ x - ν x| := by
    calc
      _ = |countablePairing (sourceKernelLawAction K μ) f -
          countablePairing (sourceKernelLawAction K ν) f| := hstar.symm
      _ = |countablePairing μ (sourceCountableKernelAverage K f) -
          countablePairing ν (sourceCountableKernelAverage K f)| := by
        rw [sourceKernelLawAction_pairing K μ hK hrow hμ hμpos f hf,
          sourceKernelLawAction_pairing K ν hK hrow hν hνpos f hf]
      _ ≤ _ := source_countablePairing_difference_bound μ ν _ hμ hν
        (sourceCountableKernelAverage_bounded K hK hrow f hf)
  rw [setSupTotalVariation_eq_countableTotalVariation _ _ hμ' hν',
    setSupTotalVariation_eq_countableTotalVariation _ _ hμ hν]
  exact div_le_div_of_nonneg_right hbound (by norm_num)

/-- The original law iterated under the original transition matrix. -/
def sourceKernelLawIterate {E : Type*} (K : E → E → ℝ) (ν : E → ℝ) : ℕ → E → ℝ
  | 0 => ν
  | n + 1 => sourceKernelLawAction K (sourceKernelLawIterate K ν n)

theorem sourceKernelLawIterate_probability
    {E : Type*} (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (ν : E → ℝ) (hν : HasSum ν 1) (hνpos : ∀ x, 0 ≤ ν x) :
    ∀ n, HasSum (sourceKernelLawIterate K ν n) 1 ∧
      ∀ x, 0 ≤ sourceKernelLawIterate K ν n x := by
  intro n
  induction n with
  | zero => exact ⟨hν, hνpos⟩
  | succ n ih => exact sourceKernelLawAction_probability K _ hK hrow ih.1 ih.2

/-- Matrix powers are exactly iteration of each Dirac row under K. -/
theorem source_realKernelPower_row_eq_lawIterate
    {E : Type*} [Countable E] [DecidableEq E] (K : E → E → ℝ) (x : E) :
    ∀ n, realKernelPower K n x =
      sourceKernelLawIterate K (fun y => if x = y then 1 else 0) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    change (∑' z, realKernelPower K n x z * K z y) = _
    rw [ih]
    rfl

/-- All actual matrix-power rows are probability masses. -/
theorem source_realKernelPower_probability
    {E : Type*} [Countable E] [DecidableEq E] (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1) :
    ∀ n x, HasSum (realKernelPower K n x) 1 ∧ ∀ y, 0 ≤ realKernelPower K n x y := by
  intro n x
  rw [source_realKernelPower_row_eq_lawIterate K x n]
  have hd : HasSum (fun y => if x = y then (1 : ℝ) else 0) 1 := by
    simpa only [eq_comm] using hasSum_ite_eq x (1 : ℝ)
  exact sourceKernelLawIterate_probability K hK hrow _ hd (fun y => by split_ifs <;> norm_num) n

/-- The source notation νP^n agrees with the actual stochastic matrix powers. -/
theorem sourceKernelLawIterate_eq_matrix_power_action
    {E : Type*} [Countable E] [DecidableEq E] (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (ν : E → ℝ) (hν : HasSum ν 1) (hνpos : ∀ x, 0 ≤ ν x) :
    ∀ n, sourceKernelLawIterate K ν n = sourceKernelLawAction (realKernelPower K n) ν := by
  intro n
  induction n with
  | zero =>
    funext y
    simp [sourceKernelLawIterate, sourceKernelLawAction, realKernelPower]
  | succ n ih =>
    funext y
    change sourceKernelLawAction K (sourceKernelLawIterate K ν n) y = _
    rw [ih]
    have hPn := source_realKernelPower_probability K hK hrow n
    have hfy (z : E) : |K z y| ≤ 1 := by
      rw [abs_of_nonneg (hK z y)]
      calc
        K z y ≤ ∑' w, K z w := (hrow z).summable.le_tsum y (fun w _ => hK z w)
        _ = 1 := (hrow z).tsum_eq
    exact sourceKernelLawAction_pairing (realKernelPower K n) ν
      (fun x z => (hPn x).2 z) (fun x => (hPn x).1) hν hνpos (fun z => K z y) hfy

/-- The source invariant-law corollary, for every time n and every initial law. -/
theorem source_invariant_totalVariation_nonincreasing
    {E : Type*} [Countable E] (K : E → E → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hrow : ∀ x, HasSum (K x) 1)
    (ν μ : E → ℝ) (hν : HasSum ν 1) (hμ : HasSum μ 1)
    (hνpos : ∀ x, 0 ≤ ν x) (hμpos : ∀ x, 0 ≤ μ x)
    (hinv : sourceKernelLawAction K μ = μ) :
    ∀ n, setSupTotalVariation (sourceKernelLawIterate K ν (n + 1)) μ ≤
      setSupTotalVariation (sourceKernelLawIterate K ν n) μ := by
  intro n
  obtain ⟨hn, hnpos⟩ := sourceKernelLawIterate_probability K hK hrow ν hν hνpos n
  have hc := source_markov_totalVariation_contraction K hK hrow
    (sourceKernelLawIterate K ν n) μ hn hμ hnpos hμpos
  simpa only [sourceKernelLawIterate, hinv] using hc

end ProSto.Markov
