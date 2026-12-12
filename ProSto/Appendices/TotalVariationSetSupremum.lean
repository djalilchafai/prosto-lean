import ProSto.Appendices.TotalVariationPointwiseConvergence

set_option maxHeartbeats 500000

open Filter Topology

/-!
# Set-supremum and half-`ℓ¹` formulas for countable total variation

Source: `ch-appendices.tex`, Lemma `vt`, items (i) and (iii), and the use of
that formula in Lemma `vtcvl`, implication (ii)⇒(iii), lines 131–148. For
nonnegative summable probability masses, this module proves that the supremum
over all subsets equals half the sum of absolute pointwise differences. The
upper bound for every set follows the source's sign-test function and the
`ℓ¹` estimate for bounded pairings; equality is attained at
`A* = {x | μ x ≥ ν x}`. This links the source's set-supremum TV
to the half-`ℓ¹` TV used in `TotalVariationPointwiseConvergence`.
-/

namespace ProSto.Appendices

noncomputable section

/-- Mass of a set under a countable point-mass function. -/
def countableSetMass {α : Type*} (μ : α → ℝ) (A : Set α) : ℝ :=
  ∑' x : A, μ x

/-- The source's set-supremum definition of total variation on a countable
space, with the mass of each set represented by a `tsum` over its subtype. -/
def setSupTotalVariation {α : Type*} (μ ν : α → ℝ) : ℝ :=
  sSup (Set.range fun A : Set α =>
    |countableSetMass μ A - countableSetMass ν A|)

/-- The pairing of a point-mass function and a test function. -/
def countablePairing {α : Type*} (μ f : α → ℝ) : ℝ :=
  ∑' x, μ x * f x

/-- The source's sign test `1_A - 1_(Aᶜ)`. -/
noncomputable def setSignFunction {α : Type*} (A : Set α) (x : α) : ℝ := by
  classical
  exact if x ∈ A then 1 else -1

/-- Values of the functional-duality expression, restricted to tests with
supremum norm at most one. -/
def boundedPairingValues {α : Type*} (μ ν : α → ℝ) : Set ℝ :=
  Set.range fun f : {f : α → ℝ // ∀ x, |f x| ≤ 1} =>
    |countablePairing μ f.val - countablePairing ν f.val|

private theorem summable_mul_bounded {α : Type*}
    (μ f : α → ℝ) (hμ : Summable μ) (hf : ∀ x, |f x| ≤ 1) :
    Summable (fun x => μ x * f x) := by
  apply Summable.of_norm_bounded hμ.abs
  intro x
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |μ x| * |f x| ≤ |μ x| * 1 :=
      mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
    _ = |μ x| := mul_one _

private theorem abs_tsum_le_tsum_abs {α : Type*}
    (f : α → ℝ) (hf : Summable f) :
    |∑' x, f x| ≤ ∑' x, |f x| := by
  have hpos : (∑' x, f x) ≤ ∑' x, |f x| :=
    Summable.tsum_le_tsum (fun x => le_abs_self (f x)) hf hf.abs
  have hneg : -(∑' x, f x) ≤ ∑' x, |f x| := by
    calc
      -(∑' x, f x) = ∑' x, -f x := by rw [tsum_neg]
      _ ≤ ∑' x, |f x| :=
        Summable.tsum_le_tsum (fun x => neg_le_abs (f x)) hf.neg hf.abs
  exact abs_le.mpr ⟨by simpa using neg_le_neg hneg, hpos⟩

/-- The functional duality estimate used in the source: when `|f| ≤ 1`,
the difference of pairings is bounded by the `ℓ¹` distance. -/
private theorem pairing_difference_abs_le_l1 {α : Type*}
    (μ ν f : α → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1)
    (hf : ∀ x, |f x| ≤ 1) :
    |countablePairing μ f - countablePairing ν f| ≤
      ∑' x, |μ x - ν x| := by
  let d : α → ℝ := fun x => μ x - ν x
  have hμf : Summable (fun x => μ x * f x) :=
    summable_mul_bounded μ f hμ.summable hf
  have hνf : Summable (fun x => ν x * f x) :=
    summable_mul_bounded ν f hν.summable hf
  have hd : Summable (fun x => d x * f x) := by
    apply Summable.of_norm_bounded (hμ.summable.sub hν.summable).abs
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |d x| * |f x| ≤ |d x| * 1 :=
        mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
      _ = |d x| := mul_one _
  have hpair : countablePairing μ f - countablePairing ν f =
      ∑' x, d x * f x := by
    have hsum : (∑' x, d x * f x) =
        ∑' x, (μ x * f x - ν x * f x) := by
      apply tsum_congr
      intro x
      dsimp [d]
      ring
    rw [hsum, Summable.tsum_sub hμf hνf]
    rfl
  rw [hpair]
  calc
    |∑' x, d x * f x| ≤ ∑' x, |d x * f x| := abs_tsum_le_tsum_abs _ hd
    _ ≤ ∑' x, |d x| :=
      Summable.tsum_le_tsum
        (fun x => by
          rw [abs_mul]
          calc
            |d x| * |f x| ≤ |d x| * 1 :=
              mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
            _ = |d x| := mul_one _)
        hd.abs ((hμ.summable.sub hν.summable).abs)

/-- The set sign test converts the difference of set masses into half the
functional difference, as in the source's proof of `(ii)` from `(i)`. -/
private theorem setSign_pairing_eq_two_mul_mass_diff {α : Type*}
    (μ ν : α → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1) (A : Set α) :
    countablePairing μ (setSignFunction A) - countablePairing ν (setSignFunction A) =
      2 * (countableSetMass μ A - countableSetMass ν A) := by
  classical
  let d : α → ℝ := fun x => μ x - ν x
  let sA : ℝ := ∑' x : A, d x
  let sAc : ℝ := ∑' x : (Aᶜ : Set α), d x
  have hd : Summable d := hμ.summable.sub hν.summable
  have hdf : Summable (fun x => d x * setSignFunction A x) := by
    exact summable_mul_bounded d (setSignFunction A) hd
      (fun x => by simp only [setSignFunction]; split_ifs <;> norm_num)
  have hμf : Summable (fun x => μ x * setSignFunction A x) :=
    summable_mul_bounded μ (setSignFunction A) hμ.summable
      (fun x => by simp only [setSignFunction]; split_ifs <;> norm_num)
  have hνf : Summable (fun x => ν x * setSignFunction A x) :=
    summable_mul_bounded ν (setSignFunction A) hν.summable
      (fun x => by simp only [setSignFunction]; split_ifs <;> norm_num)
  have hpair : countablePairing μ (setSignFunction A) -
      countablePairing ν (setSignFunction A) = ∑' x, d x * setSignFunction A x := by
    have hsum : (∑' x, (μ x * setSignFunction A x - ν x * setSignFunction A x)) =
        ∑' x, d x * setSignFunction A x := by
      apply tsum_congr
      intro x
      dsimp [d]
      ring
    calc
      countablePairing μ (setSignFunction A) -
          countablePairing ν (setSignFunction A) =
          ∑' x, (μ x * setSignFunction A x - ν x * setSignFunction A x) := by
            simp only [countablePairing]
            exact (Summable.tsum_sub hμf hνf).symm
      _ = ∑' x, d x * setSignFunction A x := hsum
  have hparts := hdf.tsum_subtype_add_tsum_subtype_compl A
  have hA : (∑' x : A, d x * setSignFunction A x) = sA := by
    apply tsum_congr
    intro x
    simp [setSignFunction, x.property, d]
  have hAc : (∑' x : (Aᶜ : Set α), d x * setSignFunction A x) = -sAc := by
    calc
      (∑' x : (Aᶜ : Set α), d x * setSignFunction A x) =
          ∑' x : (Aᶜ : Set α), -d x := by
            apply tsum_congr
            intro x
            have hx : ¬ (x : α) ∈ A := x.property
            simp [setSignFunction, hx]
      _ = -sAc := by simp [sAc, tsum_neg]
  have htotal : (∑' x, d x) = 0 := by
    rw [show d = fun x => μ x - ν x from rfl,
      Summable.tsum_sub hμ.summable hν.summable, hμ.tsum_eq, hν.tsum_eq]
    ring
  have hsplit : sA + sAc = 0 := by
    have h := hd.tsum_subtype_add_tsum_subtype_compl A
    simpa [sA, sAc, htotal] using h
  have hmass : countableSetMass μ A - countableSetMass ν A = sA := by
    dsimp [countableSetMass, sA, d]
    exact (Summable.tsum_sub (hμ.summable.subtype (· ∈ A))
      (hν.summable.subtype (· ∈ A))).symm
  have hpairMass : countablePairing μ (setSignFunction A) -
      countablePairing ν (setSignFunction A) = sA - sAc := by
    calc
      countablePairing μ (setSignFunction A) -
          countablePairing ν (setSignFunction A) = ∑' x, d x * setSignFunction A x := hpair
      _ = (∑' x : A, d x * setSignFunction A x) +
          (∑' x : (Aᶜ : Set α), d x * setSignFunction A x) := hparts.symm
      _ = sA - sAc := by rw [hA, hAc]; ring
  rw [hpairMass, hmass]
  have hsAc : sAc = -sA := by linarith
  rw [hsAc]
  ring

/-- Source Lemma `vt`, item (ii): the supremum over tests `f : E → [-1,1]`
of `|μ f - ν f|` is the `ℓ¹` distance and is attained by the sign test of
`A* = {x | μ x ≥ ν x}`. This states the functional duality directly; the
factor `1/2` in the source's DVT formula follows from
`setSupTotalVariation_eq_countableTotalVariation` and
`setSign_pairing_eq_two_mul_mass_diff`.
-/
theorem boundedPairingSup_eq_l1_and_attained
    {α : Type*} [Countable α]
    (μ ν : α → ℝ) (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    sSup (boundedPairingValues μ ν) = ∑' x, |μ x - ν x| ∧
      |countablePairing μ (setSignFunction {x | μ x ≥ ν x}) -
        countablePairing ν (setSignFunction {x | μ x ≥ ν x})| =
          ∑' x, |μ x - ν x| := by
  classical
  let d : α → ℝ := fun x => μ x - ν x
  let l1 : ℝ := ∑' x, |d x|
  let Astar : Set α := {x | μ x ≥ ν x}
  have hbounded : BddAbove (boundedPairingValues μ ν) := by
    refine ⟨l1, ?_⟩
    rintro r ⟨f, rfl⟩
    exact pairing_difference_abs_le_l1 μ ν f.val hμ hν f.property
  have hnonempty : (boundedPairingValues μ ν).Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨⟨fun _ => 0, ?_⟩, ?_⟩
    · intro x
      simp
    · simp [countablePairing]
  have hstar_point : ∀ x, d x * setSignFunction Astar x = |d x| := by
    intro x
    by_cases hx : μ x ≥ ν x
    · have hdx : 0 ≤ d x := sub_nonneg.mpr hx
      simp [setSignFunction, Astar, hx, d, abs_of_nonneg hdx]
    · have hdx : d x ≤ 0 := sub_nonpos.mpr (le_of_not_ge hx)
      simp [setSignFunction, Astar, hx, d, abs_of_nonpos hdx]
  have hstar : countablePairing μ (setSignFunction Astar) -
      countablePairing ν (setSignFunction Astar) = l1 := by
    have hsum : (∑' x, d x * setSignFunction Astar x) = l1 := by
      calc
        (∑' x, d x * setSignFunction Astar x) = ∑' x, |d x| := by
          apply tsum_congr
          exact hstar_point
        _ = l1 := by rfl
    have hdiff : countablePairing μ (setSignFunction Astar) -
        countablePairing ν (setSignFunction Astar) =
          ∑' x, d x * setSignFunction Astar x := by
      let d' : α → ℝ := fun x => μ x - ν x
      have hmuf := summable_mul_bounded μ (setSignFunction Astar)
        hμ.summable (fun x => by simp only [setSignFunction]; split_ifs <;> norm_num)
      have hnuf := summable_mul_bounded ν (setSignFunction Astar)
        hν.summable (fun x => by simp only [setSignFunction]; split_ifs <;> norm_num)
      calc
        countablePairing μ (setSignFunction Astar) -
            countablePairing ν (setSignFunction Astar) =
            ∑' x, (μ x * setSignFunction Astar x -
              ν x * setSignFunction Astar x) := by
                simp only [countablePairing]
                exact (Summable.tsum_sub hmuf hnuf).symm
        _ = ∑' x, d x * setSignFunction Astar x := by
          apply tsum_congr
          intro x
          dsimp [d]
          ring
    rw [hdiff, hsum]
  constructor
  · apply le_antisymm
    · apply csSup_le hnonempty
      rintro r ⟨f, rfl⟩
      exact pairing_difference_abs_le_l1 μ ν f.val hμ hν f.property
    · apply le_csSup hbounded
      refine ⟨⟨setSignFunction Astar, ?_⟩, ?_⟩
      · intro x
        simp only [setSignFunction]
        split_ifs <;> norm_num
      · change |countablePairing μ (setSignFunction Astar) -
          countablePairing ν (setSignFunction Astar)| = l1
        rw [hstar, abs_of_nonneg]
        exact tsum_nonneg (fun x => abs_nonneg (d x))
  · change |countablePairing μ (setSignFunction Astar) -
      countablePairing ν (setSignFunction Astar)| = ∑' x, |μ x - ν x|
    rw [hstar, abs_of_nonneg]
    exact tsum_nonneg (fun x => abs_nonneg (μ x - ν x))

private theorem tsum_abs_difference_summable {α : Type*}
    (μ ν : α → ℝ) (hμ : Summable μ) (hν : Summable ν) :
    Summable (fun x => |μ x - ν x|) := by
  exact (hμ.sub hν).abs

private theorem countableSetMass_sub_eq_tsum_sub {α : Type*}
    (μ ν : α → ℝ) (hμ : Summable μ) (hν : Summable ν) (A : Set α) :
    countableSetMass μ A - countableSetMass ν A =
      ∑' x : A, (μ x - ν x) := by
  exact (Summable.tsum_sub (hμ.subtype (· ∈ A)) (hν.subtype (· ∈ A))).symm

/-- On a countable state type, the source's set-supremum TV equals the
half-`ℓ¹` formula for summable mass functions with the same total mass one.
The upper bound follows by testing the source's functional estimate on `f_A`;
equality is attained at the source's maximizing set `A*`. -/
theorem setSupTotalVariation_eq_countableTotalVariation
    {α : Type*} [Countable α]
    (μ ν : α → ℝ)
    (hμ : HasSum μ 1) (hν : HasSum ν 1) :
    setSupTotalVariation μ ν = countableTotalVariation μ ν := by
  classical
  let d : α → ℝ := fun x => μ x - ν x
  let l1 : ℝ := ∑' x, |d x|
  have hμsum := hμ.summable
  have hνsum := hν.summable
  have hd : Summable d := hμsum.sub hνsum
  have hAbs : Summable (fun x => |d x|) := hd.abs
  have htotal : (∑' x, d x) = 0 := by
    rw [show d = fun x => μ x - ν x from rfl, Summable.tsum_sub hμsum hνsum,
      hμ.tsum_eq, hν.tsum_eq]
    ring
  have hbound : ∀ A : Set α,
      |countableSetMass μ A - countableSetMass ν A| ≤ l1 / 2 := by
    intro A
    have hfA : ∀ x, |setSignFunction A x| ≤ 1 := by
      intro x
      simp only [setSignFunction]
      split_ifs <;> norm_num
    have hdual := pairing_difference_abs_le_l1 μ ν (setSignFunction A)
      hμ hν hfA
    rw [setSign_pairing_eq_two_mul_mass_diff μ ν hμ hν A] at hdual
    have hdual' : 2 * |countableSetMass μ A - countableSetMass ν A| ≤ l1 := by
      simpa [abs_mul] using hdual
    linarith
  have hbounded : BddAbove
      (Set.range fun A : Set α =>
        |countableSetMass μ A - countableSetMass ν A|) := by
    refine ⟨l1 / 2, ?_⟩
    rintro r ⟨A, rfl⟩
    exact hbound A
  let Astar : Set α := {x | μ x ≥ ν x}
  have hstar_nonneg : ∀ x ∈ Astar, 0 ≤ d x := by
    intro x hx
    exact sub_nonneg.mpr hx
  have hstar_compl_nonpos : ∀ x ∈ (Astarᶜ : Set α), d x ≤ 0 := by
    intro x hx
    have hx' : ¬ μ x ≥ ν x := hx
    exact sub_nonpos.mpr (le_of_not_ge hx')
  let sstar : ℝ := ∑' x : Astar, d x
  let cstar : ℝ := ∑' x : (Astarᶜ : Set α), d x
  have hstar_sum : sstar + cstar = 0 := by
    have h := hd.tsum_subtype_add_tsum_subtype_compl Astar
    simpa [sstar, cstar, htotal] using h
  have hstar_nonneg_sum : 0 ≤ sstar := by
    dsimp [sstar]
    exact tsum_nonneg (fun x : Astar => hstar_nonneg x x.property)
  have hstar_abs :
      (∑' x : Astar, |d x|) = sstar := by
    apply tsum_congr
    intro x
    exact abs_of_nonneg (hstar_nonneg x x.property)
  have hstar_compl_abs :
      (∑' x : (Astarᶜ : Set α), |d x|) = -cstar := by
    calc
      (∑' x : (Astarᶜ : Set α), |d x|) = ∑' x : (Astarᶜ : Set α), -d x := by
        apply tsum_congr
        intro x
        exact abs_of_nonpos (hstar_compl_nonpos x x.property)
      _ = -cstar := by simp [cstar, tsum_neg]
  have hstar_l1 : l1 = 2 * sstar := by
    have h := hAbs.tsum_subtype_add_tsum_subtype_compl Astar
    have hcstar : -cstar = sstar := by linarith [hstar_sum]
    rw [hstar_abs, hstar_compl_abs, hcstar] at h
    calc
      l1 = sstar + sstar := by simpa [l1, d] using h.symm
      _ = 2 * sstar := by ring
  have hstar_mass :
      countableSetMass μ Astar - countableSetMass ν Astar = sstar := by
    simpa [sstar, d] using countableSetMass_sub_eq_tsum_sub μ ν hμsum hνsum Astar
  have hstar_value :
      |countableSetMass μ Astar - countableSetMass ν Astar| = l1 / 2 := by
    rw [hstar_mass, abs_of_nonneg hstar_nonneg_sum, hstar_l1]
    ring
  apply le_antisymm
  · apply csSup_le
    · exact ⟨|countableSetMass μ ∅ - countableSetMass ν ∅|,
        ⟨∅, rfl⟩⟩
    · rintro r ⟨A, rfl⟩
      exact hbound A
  · apply le_csSup hbounded
    exact ⟨Astar, hstar_value⟩

/-- The source-defined set-supremum TV also tends to zero under the pointwise
mass convergence hypothesis of `vtcvl` (ii)⇒(iii), by the identity proved
above and the finite-set/tail argument in the imported module. -/
theorem setSupTotalVariation_tendsto_of_pointwise
    {α : Type*} [Countable α]
    (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hμ : HasSum μ 1)
    (hμ_nonneg : ∀ x, 0 ≤ μ x)
    (hμn : ∀ n, HasSum (μn n) 1)
    (hμn_nonneg : ∀ n x, 0 ≤ μn n x)
    (hpointwise : ∀ x, Tendsto (fun n => μn n x) atTop (𝓝 (μ x))) :
    Tendsto (fun n => setSupTotalVariation (μn n) μ) atTop (𝓝 0) := by
  have htv (n : ℕ) := setSupTotalVariation_eq_countableTotalVariation
    (μn n) μ (hμn n) hμ
  simpa only [htv] using
    pointwise_convergence_implies_countableTV_tendsto μ μn hμ hμ_nonneg
      hμn hμn_nonneg hpointwise

end
end ProSto.Appendices
