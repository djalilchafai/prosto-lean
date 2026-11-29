import ProSto.Appendices.TotalVariationOverlapCountable
import ProSto.Appendices.MaximalCouplingResiduals

/-!
# Countable maximal coupling

Source: `ch-appendices.tex`, proof of Lemma `vt`, item (v), lines 80–107.
The construction follows the three source cases for the total overlap
`p = Σₓ min(μ x, ν x)`: independent coupling when `p = 0`, the diagonal copy
when `p = 1`, and the Bernoulli mixture of the normalized common part and
independent residual laws when `0 < p < 1`.

The construction is expressed as a joint PMF on `α × α`. This is the
countable-mass form of the source's pair of random variables. This module
optimizes over joint PMFs and their coordinate events; it does not construct an
ambient probability space with measurable random-variable maps.
-/

namespace ProSto.Appendices

noncomputable section

open scoped ENNReal

/-- Pointwise mass common to the two laws. -/
def countableOverlapMass {α : Type*} (μ ν : PMF α) (x : α) : ENNReal :=
  min (μ x) (ν x)

/-- The overlap probability `p` in the source's maximal-coupling proof. -/
def overlapTotalENN {α : Type*} (μ ν : PMF α) : ENNReal :=
  ∑' x, countableOverlapMass μ ν x

/-- Residual mass of the first marginal after removing the common part. -/
def countableFirstResidual {α : Type*} (μ ν : PMF α) (x : α) : ENNReal :=
  μ x - countableOverlapMass μ ν x

/-- Residual mass of the second marginal after removing the common part. -/
def countableSecondResidual {α : Type*} (μ ν : PMF α) (x : α) : ENNReal :=
  ν x - countableOverlapMass μ ν x

/-- A countable joint PMF is a coupling when its two coordinate marginals are
the given laws. -/
def IsCountableCoupling {α : Type*} (μ ν : PMF α) (π : PMF (α × α)) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- Diagonal mass of a joint law, the probability that the coupled coordinates
agree. -/
def diagonalMass {α : Type*} (π : PMF (α × α)) : ENNReal :=
  ∑' x, π (x, x)

/-- Mass of the event where the two coordinates disagree. -/
noncomputable def disagreementMass {α : Type*} (π : PMF (α × α)) : ENNReal := by
  classical
  exact ∑' z, if z.1 ≠ z.2 then π z else 0

/-- The disagreement event is the complement of the diagonal event. -/
theorem disagreementMass_eq_one_sub_diagonalMass {α : Type*}
    (π : PMF (α × α)) :
    disagreementMass π = 1 - diagonalMass π := by
  classical
  have hdiag : (∑' z : α × α, if z.1 = z.2 then π z else 0) = diagonalMass π := by
    calc
      (∑' z : α × α, if z.1 = z.2 then π z else 0) =
          ∑' z : α × α,
            (fun x y => if x = y then π (x, y) else 0) z.1 z.2 := by rfl
      _ = ∑' x, ∑' y, if x = y then π (x, y) else 0 :=
        ENNReal.tsum_prod (f := fun x y => if x = y then π (x, y) else 0)
      _ = ∑' x, π (x, x) := by
        apply tsum_congr
        intro x
        simp
      _ = diagonalMass π := rfl
  have htotal : diagonalMass π + disagreementMass π = 1 := by
    calc
      diagonalMass π + disagreementMass π =
          (∑' z : α × α, if z.1 = z.2 then π z else 0) +
            (∑' z : α × α, if z.1 ≠ z.2 then π z else 0) := by
              rw [hdiag]
              rfl
      _ = ∑' z : α × α,
            ((if z.1 = z.2 then π z else 0) +
              (if z.1 ≠ z.2 then π z else 0)) := by rw [ENNReal.tsum_add]
      _ = ∑' z : α × α, π z := by
            apply tsum_congr
            intro z
            by_cases hz : z.1 = z.2 <;> simp [hz]
      _ = 1 := π.tsum_coe
  have htop : diagonalMass π ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (by rw [← htotal]; exact le_add_of_nonneg_right (by positivity))
  exact ENNReal.eq_sub_of_add_eq htop (by simpa [add_comm] using htotal)

/-- Normalize a summable nonnegative weight function by its finite nonzero
total mass. This is the source's normalization of the overlap or residual law.
-/
def normalizeCountableWeights {α : Type*}
    (w : α → ENNReal) (p : ENNReal) (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (hsum : ∑' x, w x = p) : PMF α :=
  ⟨fun x => w x / p, by
    have hdiv : (∑' x, w x / p) = (∑' x, w x) / p := by
      calc
        (∑' x, w x / p) = ∑' x, w x * p⁻¹ := by
          apply tsum_congr
          intro x
          exact div_eq_mul_inv (w x) p
        _ = (∑' x, w x) * p⁻¹ := ENNReal.tsum_mul_right
        _ = (∑' x, w x) / p := (div_eq_mul_inv _ _).symm
    have htotal : (∑' x, w x / p) = 1 := by
      rw [hdiv, hsum]
      exact ENNReal.div_self hp0 hpTop
    rw [← htotal]
    exact ENNReal.summable.hasSum⟩

@[simp]
theorem normalizeCountableWeights_apply {α : Type*}
    (w : α → ENNReal) (p : ENNReal) (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    (hsum : ∑' x, w x = p) (x : α) :
    normalizeCountableWeights w p hp0 hpTop hsum x = w x / p := rfl

private theorem countableOverlap_le_one {α : Type*} (μ ν : PMF α) :
    overlapTotalENN μ ν ≤ 1 := by
  calc
    overlapTotalENN μ ν ≤ ∑' x, μ x :=
      ENNReal.tsum_le_tsum fun x => min_le_left (μ x) (ν x)
    _ = 1 := μ.tsum_coe

private theorem firstResidual_total {α : Type*} (μ ν : PMF α) :
    (∑' x, countableFirstResidual μ ν x) = 1 - overlapTotalENN μ ν := by
  have hsum : overlapTotalENN μ ν +
      (∑' x, countableFirstResidual μ ν x) = 1 := by
    calc
      overlapTotalENN μ ν + (∑' x, countableFirstResidual μ ν x) =
          ∑' x, (countableOverlapMass μ ν x + countableFirstResidual μ ν x) := by
            rw [ENNReal.tsum_add]
            rfl
      _ = ∑' x, μ x := by
        apply tsum_congr
        intro x
        exact add_tsub_cancel_of_le (min_le_left (μ x) (ν x))
      _ = 1 := μ.tsum_coe
  have htop : overlapTotalENN μ ν ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (countableOverlap_le_one μ ν)
  exact ENNReal.eq_sub_of_add_eq htop (by simpa [add_comm] using hsum)

private theorem secondResidual_total {α : Type*} (μ ν : PMF α) :
    (∑' x, countableSecondResidual μ ν x) = 1 - overlapTotalENN μ ν := by
  simpa [countableSecondResidual, countableFirstResidual, countableOverlapMass,
    overlapTotalENN, min_comm] using firstResidual_total ν μ

/-- The overlap law U, normalized by its countable total mass `p`. -/
def countableOverlapLaw {α : Type*} (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞) : PMF α :=
  normalizeCountableWeights (countableOverlapMass μ ν) (overlapTotalENN μ ν)
    hp0 hpTop rfl

@[simp]
theorem countableOverlapLaw_apply {α : Type*} (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞) (x : α) :
    countableOverlapLaw μ ν hp0 hpTop x =
      countableOverlapMass μ ν x / overlapTotalENN μ ν := rfl

/-- The normalized first residual law V in the source's middle case. -/
def countableFirstResidualLaw {α : Type*} (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) : PMF α :=
  normalizeCountableWeights (countableFirstResidual μ ν)
    (1 - overlapTotalENN μ ν) hd0 hdTop (firstResidual_total μ ν)

@[simp]
theorem countableFirstResidualLaw_apply {α : Type*} (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) (x : α) :
    countableFirstResidualLaw μ ν hd0 hdTop x =
      countableFirstResidual μ ν x / (1 - overlapTotalENN μ ν) := rfl

/-- The normalized second residual law W in the source's middle case. -/
def countableSecondResidualLaw {α : Type*} (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) : PMF α :=
  normalizeCountableWeights (countableSecondResidual μ ν)
    (1 - overlapTotalENN μ ν) hd0 hdTop (secondResidual_total μ ν)

@[simp]
theorem countableSecondResidualLaw_apply {α : Type*} (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) (x : α) :
    countableSecondResidualLaw μ ν hd0 hdTop x =
      countableSecondResidual μ ν x / (1 - overlapTotalENN μ ν) := rfl

/-- The diagonal coupling obtained by sampling from μ once and copying the
sample, corresponding to the source's endpoint case p=1. -/
def countableCopiedCoupling {α : Type*} (μ : PMF α) : PMF (α × α) :=
  copiedCoupling μ

@[simp]
theorem countableCopiedCoupling_apply {α : Type*} (μ : PMF α) (x : α) :
    countableCopiedCoupling μ (x, x) = μ x := by
  classical
  simp [countableCopiedCoupling, copiedCoupling, PMF.map_apply]

theorem countableCopiedCoupling_marginals {α : Type*} (μ : PMF α) :
    IsCountableCoupling μ μ (countableCopiedCoupling μ) := by
  exact copiedCoupling_marginals μ

/-- The independent joint law used in the source's p=0 endpoint and for the
two residual laws in the middle case. -/
def countableIndependentCoupling {α : Type*} (μ ν : PMF α) : PMF (α × α) :=
  independentCoupling μ ν

theorem countableIndependentCoupling_apply {α : Type*}
    (μ ν : PMF α) (x y : α) :
    countableIndependentCoupling μ ν (x, y) = μ x * ν y := by
  classical
  rw [countableIndependentCoupling, independentCoupling, PMF.bind_apply]
  have hinner (a : α) :
      (∑' b, if x = a ∧ y = b then ν b else 0) =
        if x = a then ν y else 0 := by
    by_cases h : x = a
    · subst a
      simp
    · simp [h]
  simp_rw [PMF.map_apply, Prod.mk.injEq, hinner]
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    have hxa : x ≠ a := fun h => ha h.symm
    simp [hxa]

theorem countableIndependentCoupling_marginals {α : Type*}
    (μ ν : PMF α) :
    IsCountableCoupling μ ν (countableIndependentCoupling μ ν) := by
  exact independentCoupling_marginals μ ν

/-- Every coupling puts at most the overlap mass on the diagonal. This is the
lower-bound half of the source's minimal-disagreement statement. -/
theorem diagonalMass_le_overlap {α : Type*}
    (μ ν : PMF α) (π : PMF (α × α)) (hπ : IsCountableCoupling μ ν π) :
    diagonalMass π ≤ overlapTotalENN μ ν := by
  classical
  apply ENNReal.tsum_le_tsum
  intro x
  have hfst_eq : (π.map Prod.fst) x = μ x := congrArg (fun ρ : PMF α => ρ x) hπ.1
  have hsnd_eq : (π.map Prod.snd) x = ν x := congrArg (fun ρ : PMF α => ρ x) hπ.2
  have hfst : π (x, x) ≤ μ x := by
    calc
      π (x, x) ≤ ∑' z : α × α, if x = z.1 then π z else 0 := by
        calc
          π (x, x) = (if x = (x, x).1 then π (x, x) else 0) := by simp
          _ ≤ ∑' z : α × α, if x = z.1 then π z else 0 :=
            ENNReal.le_tsum (f := fun z : α × α => if x = z.1 then π z else 0) (x, x)
      _ = (π.map Prod.fst) x := by rw [PMF.map_apply]
      _ = μ x := hfst_eq
  have hsnd : π (x, x) ≤ ν x := by
    calc
      π (x, x) ≤ ∑' z : α × α, if x = z.2 then π z else 0 := by
        calc
          π (x, x) = (if x = (x, x).2 then π (x, x) else 0) := by simp
          _ ≤ ∑' z : α × α, if x = z.2 then π z else 0 :=
            ENNReal.le_tsum (f := fun z : α × α => if x = z.2 then π z else 0) (x, x)
      _ = (π.map Prod.snd) x := by rw [PMF.map_apply]
      _ = ν x := hsnd_eq
  exact le_min_iff.mpr ⟨hfst, hsnd⟩

/-- The copied coupling has diagonal mass one, as in the source's p=1 case. -/
theorem countableCopiedCoupling_diagonalMass {α : Type*} (μ : PMF α) :
    diagonalMass (countableCopiedCoupling μ) = 1 := by
  simp [diagonalMass, countableCopiedCoupling_apply, μ.tsum_coe]

/-- Zero overlap forces every pointwise overlap to vanish. -/
private theorem overlapMass_eq_zero_of_total_eq_zero {α : Type*}
    (μ ν : PMF α) (hp : overlapTotalENN μ ν = 0) (x : α) :
    countableOverlapMass μ ν x = 0 := by
  have h := (ENNReal.tsum_eq_zero.mp hp) x
  exact h

/-- The independent coupling has zero diagonal mass when the supports are
disjoint, as in the source's p=0 case. -/
theorem countableIndependentCoupling_diagonalMass_eq_zero {α : Type*}
    (μ ν : PMF α) (hp : overlapTotalENN μ ν = 0) :
    diagonalMass (countableIndependentCoupling μ ν) = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  rw [countableIndependentCoupling_apply]
  have hmin := overlapMass_eq_zero_of_total_eq_zero μ ν hp x
  rcases min_eq_zero.mp hmin with hμ | hν
  · simp [hμ]
  · simp [hν]

/-- The explicit Bernoulli variable in the source's middle-case mixture. -/
def overlapBernoulli (p : ENNReal) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then p else 1 - p) (by
    simp [add_tsub_cancel_of_le hp])

@[simp]
theorem overlapBernoulli_true (p : ENNReal) (hp : p ≤ 1) :
    overlapBernoulli p hp true = p := by
  simp [overlapBernoulli]

@[simp]
theorem overlapBernoulli_false (p : ENNReal) (hp : p ≤ 1) :
    overlapBernoulli p hp false = 1 - p := by
  simp [overlapBernoulli]

/-- Mix two joint PMFs using the source's Bernoulli choice. -/
def bernoulliMixture {α : Type*} (p : ENNReal) (hp : p ≤ 1)
    (common residual : PMF α) : PMF α :=
  (overlapBernoulli p hp).bind (fun b => if b then common else residual)

@[simp]
theorem bernoulliMixture_apply {α : Type*} (p : ENNReal) (hp : p ≤ 1)
    (common residual : PMF α) (x : α) :
    bernoulliMixture p hp common residual x =
      p * common x + (1 - p) * residual x := by
  classical
  rw [bernoulliMixture, PMF.bind_apply]
  simp [overlapBernoulli]

/-- The common-part coupling `(U,U)` from the source's middle case. -/
def countableCommonPartCoupling {α : Type*} (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞) : PMF (α × α) :=
  countableCopiedCoupling (countableOverlapLaw μ ν hp0 hpTop)

/-- The independent residual coupling `(V,W)` from the source's middle case. -/
def countableResidualCoupling {α : Type*} (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) : PMF (α × α) :=
  countableIndependentCoupling
    (countableFirstResidualLaw μ ν hd0 hdTop)
    (countableSecondResidualLaw μ ν hd0 hdTop)

/-- The source's middle coupling: choose `(U,U)` with Bernoulli probability p,
otherwise take the independent residual pair `(V,W)`. -/
def countableMiddleCoupling {α : Type*} (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) : PMF (α × α) :=
  bernoulliMixture (overlapTotalENN μ ν) (countableOverlap_le_one μ ν)
    (countableCommonPartCoupling μ ν hp0 hpTop)
    (countableResidualCoupling μ ν hd0 hdTop)

private theorem countableMiddleCoupling_firstMarginal {α : Type*}
    (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) :
    (countableMiddleCoupling μ ν hp0 hpTop hd0 hdTop).map Prod.fst = μ := by
  let U := countableOverlapLaw μ ν hp0 hpTop
  let V := countableFirstResidualLaw μ ν hd0 hdTop
  let W := countableSecondResidualLaw μ ν hd0 hdTop
  let common := countableCommonPartCoupling μ ν hp0 hpTop
  let residual := countableResidualCoupling μ ν hd0 hdTop
  have hcommon : common.map Prod.fst = U := by
    exact (countableCopiedCoupling_marginals U).1
  have hresidual : residual.map Prod.fst = V := by
    exact (countableIndependentCoupling_marginals V W).1
  have hmap :
      (bernoulliMixture (overlapTotalENN μ ν) (countableOverlap_le_one μ ν)
        common residual).map Prod.fst =
        bernoulliMixture (overlapTotalENN μ ν) (countableOverlap_le_one μ ν)
          (common.map Prod.fst) (residual.map Prod.fst) := by
    classical
    ext x
    simp only [PMF.map_apply, bernoulliMixture_apply]
    calc
      (∑' a, if x = a.1 then
          overlapTotalENN μ ν * common a + (1 - overlapTotalENN μ ν) * residual a
        else 0) =
          ∑' a, (overlapTotalENN μ ν * (if x = a.1 then common a else 0) +
            (1 - overlapTotalENN μ ν) * (if x = a.1 then residual a else 0)) := by
              apply tsum_congr
              intro a
              by_cases h : x = a.1 <;> simp [h]
      _ = (∑' a, overlapTotalENN μ ν * (if x = a.1 then common a else 0)) +
          (∑' a, (1 - overlapTotalENN μ ν) * (if x = a.1 then residual a else 0)) :=
            ENNReal.tsum_add
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rw [countableMiddleCoupling, hmap, hcommon, hresidual]
  ext x
  rw [bernoulliMixture_apply]
  simp only [U, V, countableOverlapLaw_apply, countableFirstResidualLaw_apply]
  rw [ENNReal.mul_div_cancel hp0 hpTop, ENNReal.mul_div_cancel hd0 hdTop]
  exact add_tsub_cancel_of_le (min_le_left (μ x) (ν x))

private theorem countableMiddleCoupling_secondMarginal {α : Type*}
    (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) :
    (countableMiddleCoupling μ ν hp0 hpTop hd0 hdTop).map Prod.snd = ν := by
  let U := countableOverlapLaw μ ν hp0 hpTop
  let V := countableFirstResidualLaw μ ν hd0 hdTop
  let W := countableSecondResidualLaw μ ν hd0 hdTop
  let common := countableCommonPartCoupling μ ν hp0 hpTop
  let residual := countableResidualCoupling μ ν hd0 hdTop
  have hcommon : common.map Prod.snd = U := by
    exact (countableCopiedCoupling_marginals U).2
  have hresidual : residual.map Prod.snd = W := by
    exact (countableIndependentCoupling_marginals V W).2
  have hmap :
      (bernoulliMixture (overlapTotalENN μ ν) (countableOverlap_le_one μ ν)
        common residual).map Prod.snd =
        bernoulliMixture (overlapTotalENN μ ν) (countableOverlap_le_one μ ν)
          (common.map Prod.snd) (residual.map Prod.snd) := by
    classical
    ext x
    simp only [PMF.map_apply, bernoulliMixture_apply]
    calc
      (∑' a, if x = a.2 then
          overlapTotalENN μ ν * common a + (1 - overlapTotalENN μ ν) * residual a
        else 0) =
          ∑' a, (overlapTotalENN μ ν * (if x = a.2 then common a else 0) +
            (1 - overlapTotalENN μ ν) * (if x = a.2 then residual a else 0)) := by
              apply tsum_congr
              intro a
              by_cases h : x = a.2 <;> simp [h]
      _ = (∑' a, overlapTotalENN μ ν * (if x = a.2 then common a else 0)) +
          (∑' a, (1 - overlapTotalENN μ ν) * (if x = a.2 then residual a else 0)) :=
            ENNReal.tsum_add
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  rw [countableMiddleCoupling, hmap, hcommon, hresidual]
  ext x
  rw [bernoulliMixture_apply]
  simp only [U, W, countableOverlapLaw_apply, countableSecondResidualLaw_apply]
  rw [ENNReal.mul_div_cancel hp0 hpTop, ENNReal.mul_div_cancel hd0 hdTop]
  exact add_tsub_cancel_of_le (min_le_right (μ x) (ν x))

private theorem countableResidualCoupling_diagonal_zero {α : Type*}
    (μ ν : PMF α)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) :
    diagonalMass (countableResidualCoupling μ ν hd0 hdTop) = 0 := by
  apply ENNReal.tsum_eq_zero.mpr
  intro x
  rw [countableResidualCoupling, countableIndependentCoupling_apply,
    countableFirstResidualLaw_apply, countableSecondResidualLaw_apply]
  by_cases h : μ x ≤ ν x
  · simp [countableFirstResidual, countableOverlapMass, min_eq_left h]
  · have h' : ν x ≤ μ x := le_of_not_ge h
    simp [countableSecondResidual, countableOverlapMass, min_eq_right h']

/-- The middle-case mixture has diagonal mass exactly p. The independent
residual component contributes zero because its two residual laws have
disjoint supports, while the copied common component contributes one. -/
private theorem countableMiddleCoupling_diagonalMass {α : Type*}
    (μ ν : PMF α)
    (hp0 : overlapTotalENN μ ν ≠ 0)
    (hpTop : overlapTotalENN μ ν ≠ ∞)
    (hd0 : 1 - overlapTotalENN μ ν ≠ 0)
    (hdTop : 1 - overlapTotalENN μ ν ≠ ∞) :
    diagonalMass (countableMiddleCoupling μ ν hp0 hpTop hd0 hdTop) =
      overlapTotalENN μ ν := by
  rw [diagonalMass]
  calc
    (∑' x, countableMiddleCoupling μ ν hp0 hpTop hd0 hdTop (x, x)) =
        ∑' x, (overlapTotalENN μ ν *
            countableCommonPartCoupling μ ν hp0 hpTop (x, x) +
          (1 - overlapTotalENN μ ν) *
            countableResidualCoupling μ ν hd0 hdTop (x, x)) := by
          apply tsum_congr
          intro x
          exact bernoulliMixture_apply _ _ _ _ _
    _ = overlapTotalENN μ ν *
          (∑' x, countableCommonPartCoupling μ ν hp0 hpTop (x, x)) +
        (1 - overlapTotalENN μ ν) *
          (∑' x, countableResidualCoupling μ ν hd0 hdTop (x, x)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    _ = overlapTotalENN μ ν *
          diagonalMass (countableCommonPartCoupling μ ν hp0 hpTop) +
        (1 - overlapTotalENN μ ν) *
          diagonalMass (countableResidualCoupling μ ν hd0 hdTop) := rfl
    _ = overlapTotalENN μ ν := by
          rw [countableCommonPartCoupling, countableCopiedCoupling_diagonalMass,
            countableResidualCoupling_diagonal_zero]
          simp

private def pmfToRealMass {α : Type*} (μ : PMF α) : α → ℝ :=
  fun x => (μ x).toReal

private theorem pmfToRealMass_hasSum {α : Type*} (μ : PMF α) :
    HasSum (pmfToRealMass μ) 1 := by
  have h := ENNReal.tsum_toReal_eq (fun x => μ.apply_ne_top x)
  rw [μ.tsum_coe] at h
  have hsummable : Summable (pmfToRealMass μ) := by
    change Summable (fun x => (μ x).toReal)
    exact ENNReal.summable_toReal (by rw [μ.tsum_coe]; norm_num)
  apply hsummable.hasSum_iff.mpr
  simpa [pmfToRealMass] using h.symm

private theorem pmfToRealMass_nonneg {α : Type*} (μ : PMF α) (x : α) :
    0 ≤ pmfToRealMass μ x := ENNReal.toReal_nonneg

private theorem countableOverlap_pmfToReal_eq {α : Type*} [Countable α]
    (μ ν : PMF α) :
    countableOverlap (pmfToRealMass μ) (pmfToRealMass ν) =
      (overlapTotalENN μ ν).toReal := by
  have hfinite (x : α) : countableOverlapMass μ ν x ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact (min_le_left (μ x) (ν x)).trans (by
      simpa [μ.tsum_coe] using (ENNReal.le_tsum (f := fun y => μ y) x))
  have htsum : (overlapTotalENN μ ν).toReal =
      ∑' x, (countableOverlapMass μ ν x).toReal := by
    unfold overlapTotalENN
    exact ENNReal.tsum_toReal_eq hfinite
  calc
    countableOverlap (pmfToRealMass μ) (pmfToRealMass ν) =
        ∑' x, (countableOverlapMass μ ν x).toReal := by
          unfold countableOverlap
          apply tsum_congr
          intro x
          simp [pmfToRealMass, countableOverlapMass,
            ENNReal.toReal_min (μ.apply_ne_top x) (ν.apply_ne_top x)]
    _ = (overlapTotalENN μ ν).toReal := htsum.symm

/-- Item (iv) identifies the countable PMF overlap, after conversion to real
masses, with one minus the course's set-supremum DVT. -/
theorem pmfOverlap_eq_one_sub_DVT {α : Type*} [Countable α]
    (μ ν : PMF α) :
    (overlapTotalENN μ ν).toReal =
      1 - setSupTotalVariation (pmfToRealMass μ) (pmfToRealMass ν) := by
  rw [← countableOverlap_pmfToReal_eq μ ν]
  exact countableOverlap_eq_one_sub_totalVariation _ _
    (pmfToRealMass_hasSum μ) (pmfToRealMass_hasSum ν)
    (pmfToRealMass_nonneg μ) (pmfToRealMass_nonneg ν)

/-- For the p=1 branch, the source's item (iv) gives DVT=0; item (i)/(iii)'s
countable mass identity then gives equality of the two laws. -/
private theorem overlap_one_implies_equal {α : Type*} [Countable α]
    (μ ν : PMF α) (hp : overlapTotalENN μ ν = 1) : μ = ν := by
  let μR := pmfToRealMass μ
  let νR := pmfToRealMass ν
  have hμR := pmfToRealMass_hasSum μ
  have hνR := pmfToRealMass_hasSum ν
  have hoverlap := countableOverlap_eq_one_sub_totalVariation μR νR hμR hνR
    (pmfToRealMass_nonneg μ) (pmfToRealMass_nonneg ν)
  have hrealOverlap : countableOverlap μR νR = 1 := by
    rw [countableOverlap_pmfToReal_eq, hp]
    norm_num
  have htv : setSupTotalVariation μR νR = 0 := by
    rw [hrealOverlap] at hoverlap
    linarith
  have htvL1 := setSupTotalVariation_eq_countableTotalVariation μR νR hμR hνR
  have hsumAbs : (∑' x, |μR x - νR x|) = 0 := by
    rw [htvL1] at htv
    unfold countableTotalVariation at htv
    linarith
  have habsSummable : Summable (fun x => |μR x - νR x|) :=
    (hμR.summable.sub hνR.summable).abs
  have hpoint (x : α) : μR x = νR x := by
    have hle := habsSummable.sum_le_tsum {x} (by
      intro y hy
      exact abs_nonneg _)
    have hle0 : |μR x - νR x| ≤ 0 := by
      simpa [hsumAbs] using hle
    have habs : |μR x - νR x| = 0 := le_antisymm hle0 (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  ext x
  have htoReal : (μ x).toReal = (ν x).toReal := hpoint x
  rcases (ENNReal.toReal_eq_toReal_iff (μ x) (ν x)).mp htoReal with h | h | h
  · exact h
  · exact False.elim ((ν.apply_ne_top x) h.2)
  · exact False.elim ((μ.apply_ne_top x) h.1)

/-- Countable version of the source's three-case maximal-coupling construction.
There is a coupling whose diagonal mass is exactly the common overlap, and
every coupling has diagonal mass at most that overlap. -/
theorem exists_countable_maximal_coupling {α : Type*} [Countable α]
    (μ ν : PMF α) :
    ∃ π : PMF (α × α), IsCountableCoupling μ ν π ∧
      diagonalMass π = overlapTotalENN μ ν := by
  have hp_le := countableOverlap_le_one μ ν
  by_cases hp0 : overlapTotalENN μ ν = 0
  · refine ⟨countableIndependentCoupling μ ν,
      countableIndependentCoupling_marginals μ ν, ?_⟩
    rw [countableIndependentCoupling_diagonalMass_eq_zero μ ν hp0, hp0]
  by_cases hp1 : overlapTotalENN μ ν = 1
  · have hsame := overlap_one_implies_equal μ ν hp1
    refine ⟨countableCopiedCoupling μ, ?_, ?_⟩
    · rcases countableCopiedCoupling_marginals μ with ⟨hfst, hsnd⟩
      exact ⟨hfst, hsnd.trans hsame⟩
    · rw [countableCopiedCoupling_diagonalMass, hp1]
  · have hpPos : 0 < overlapTotalENN μ ν :=
      lt_of_le_of_ne bot_le (Ne.symm hp0)
    have hpLt : overlapTotalENN μ ν < 1 := lt_of_le_of_ne hp_le hp1
    have hpTop : overlapTotalENN μ ν ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hp_le
    have hd0 : 1 - overlapTotalENN μ ν ≠ 0 := by
      intro hd
      have hle : 1 ≤ overlapTotalENN μ ν := (tsub_eq_zero_iff_le.mp hd)
      exact (not_le_of_gt hpLt) hle
    have hdTop : 1 - overlapTotalENN μ ν ≠ ∞ := by
      exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    refine ⟨countableMiddleCoupling μ ν hpPos.ne' hpTop hd0 hdTop, ?_, ?_⟩
    · exact ⟨countableMiddleCoupling_firstMarginal μ ν hpPos.ne' hpTop hd0 hdTop,
        countableMiddleCoupling_secondMarginal μ ν hpPos.ne' hpTop hd0 hdTop⟩
    · exact countableMiddleCoupling_diagonalMass μ ν hpPos.ne' hpTop hd0 hdTop

/-- Optimality: the constructed coupling attains the largest possible diagonal
mass, equivalently the smallest possible disagreement probability. -/
theorem countableMaximalCoupling_optimal {α : Type*} [Countable α]
    (μ ν : PMF α) :
    ∃ π : PMF (α × α), IsCountableCoupling μ ν π ∧
      diagonalMass π = overlapTotalENN μ ν ∧
      ∀ ρ : PMF (α × α), IsCountableCoupling μ ν ρ →
        diagonalMass ρ ≤ diagonalMass π := by
  obtain ⟨π, hπ, hdiag⟩ := exists_countable_maximal_coupling μ ν
  refine ⟨π, hπ, hdiag, ?_⟩
  intro ρ hρ
  rw [hdiag]
  exact diagonalMass_le_overlap μ ν ρ hρ

/-- Every coupling has disagreement probability at least one minus the common
overlap. This is the diagonal majorant rewritten as the complementary event. -/
theorem disagreementMass_lower_bound {α : Type*} (μ ν : PMF α)
    (π : PMF (α × α)) (hπ : IsCountableCoupling μ ν π) :
    1 - overlapTotalENN μ ν ≤ disagreementMass π := by
  rw [disagreementMass_eq_one_sub_diagonalMass]
  have hdiag : diagonalMass π ≤ overlapTotalENN μ ν :=
    diagonalMass_le_overlap μ ν π hπ
  have hone : overlapTotalENN μ ν ≤ 1 := countableOverlap_le_one μ ν
  exact (ENNReal.sub_le_sub_iff_left (hdiag.trans hone) ENNReal.one_ne_top).2 hdiag

/-- The source's three-case coupling attains the least possible disagreement
probability, namely one minus the countable overlap. -/
theorem exists_countable_minimal_disagreement {α : Type*} [Countable α]
    (μ ν : PMF α) :
    ∃ π : PMF (α × α), IsCountableCoupling μ ν π ∧
      disagreementMass π = 1 - overlapTotalENN μ ν ∧
      ∀ ρ : PMF (α × α), IsCountableCoupling μ ν ρ →
        disagreementMass π ≤ disagreementMass ρ := by
  obtain ⟨π, hπ, hdiag⟩ := exists_countable_maximal_coupling μ ν
  refine ⟨π, hπ, ?_, ?_⟩
  · rw [disagreementMass_eq_one_sub_diagonalMass, hdiag]
  · intro ρ hρ
    rw [show disagreementMass π = 1 - overlapTotalENN μ ν by
      rw [disagreementMass_eq_one_sub_diagonalMass, hdiag]]
    exact disagreementMass_lower_bound μ ν ρ hρ

/-- The minimum disagreement probability, expressed over real masses, is the
course's DVT by item (iv). The PMF is the joint law of the coordinate pair. -/
theorem countableMinimalDisagreement_eq_DVT {α : Type*} [Countable α]
    (μ ν : PMF α) :
    ∃ π : PMF (α × α), IsCountableCoupling μ ν π ∧
      (disagreementMass π).toReal =
        setSupTotalVariation (pmfToRealMass μ) (pmfToRealMass ν) ∧
      ∀ ρ : PMF (α × α), IsCountableCoupling μ ν ρ →
        (disagreementMass π).toReal ≤ (disagreementMass ρ).toReal := by
  obtain ⟨π, hπ, hmin, hleast⟩ := exists_countable_minimal_disagreement μ ν
  refine ⟨π, hπ, ?_, ?_⟩
  · calc
      (disagreementMass π).toReal = (1 - overlapTotalENN μ ν).toReal :=
        congrArg ENNReal.toReal hmin
      _ = 1 - (overlapTotalENN μ ν).toReal :=
        ENNReal.toReal_sub_of_le (countableOverlap_le_one μ ν) ENNReal.one_ne_top
      _ = setSupTotalVariation (pmfToRealMass μ) (pmfToRealMass ν) := by
        rw [pmfOverlap_eq_one_sub_DVT]
        ring
  · intro ρ hρ
    apply ENNReal.toReal_mono
    · have hle : disagreementMass ρ ≤ 1 := by
        rw [disagreementMass_eq_one_sub_diagonalMass]
        exact tsub_le_self
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    · exact hleast ρ hρ

end
end ProSto.Appendices
