import ProSto.Markov.ActualReturnKilledMarginal

/-!
# Recurrent invariant measures are multiples of the return occupation

Source: `ch-markov.tex:inv-irr`, lines 1853–1879. The proof follows the source:
normalize at `x`, iterate the invariant equation on surviving paths to obtain
domination, then subtract the invariant return occupation in the recurrent
case. Irreducibility forces the nonnegative invariant residual to be zero.
Finite singleton masses and nonzero mass are the explicit source convention
at lines 63–74. No domination or occupation identity is an endpoint premise.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The canonical actual return occupation weight. -/
def canonicalReturnOccupationWeight (K : E → E → ℝ≥0∞)
    (hK : ∀ z, ∑' y, K z y = 1) (x y : E) : ℝ≥0∞ :=
  meanVisitsBeforeReturn (canonicalSourceLawFrom K hK x).measure
    (fun n ω => ω n) (actualFirstReturn x) y

/-- Repeated use of the invariant equation bounds the actual occupation,
provided only that the invariant weight is normalized at the starting state. -/
theorem canonicalReturnOccupation_le_normalized_invariant [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hx : μ x = 1) (y : E) :
    canonicalReturnOccupationWeight K hK x y ≤ μ y := by
  unfold canonicalReturnOccupationWeight
  rw [meanVisits_eq_tsum_actualReturnKilledMarginal]
  exact killedOccupation_tsum_le_invariant K x (actualReturnKilledMarginal K hK x)
    (actualReturnKilledMarginal_zero K hK x) (actualReturnKilledMarginal_succ K hK x)
    μ hμ hx y

/-- The general domination clause of `inv-irr`, from the original source
invariant-measure hypotheses. -/
theorem canonicalReturnOccupation_le_invariant_ratio [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hfinite : ∀ y, μ y ≠ ⊤) (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E) :
    canonicalReturnOccupationWeight K hK x y ≤ μ y / μ x := by
  have hpos := invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr x
  have hnorm := invariantENNWeight_normalize K μ hμ x (ne_of_gt hpos) (hfinite x)
  exact canonicalReturnOccupation_le_normalized_invariant K hK x
    (fun z => μ z / μ x) hnorm.1 hnorm.2 y

/-- The recurrent representation clause of `inv-irr`, first in normalized
form. The zero residual follows from irreducibility and finite cancellation. -/
theorem invariant_ratio_eq_canonicalReturnOccupation_of_recurrent [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hfinite : ∀ y, μ y ≠ ⊤) (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) (y : E) :
    μ y / μ x = canonicalReturnOccupationWeight K hK x y := by
  let L := canonicalSourceLawFrom K hK x
  let R := canonicalReturnOccupationWeight K hK x
  let ν : E → ℝ≥0∞ := fun z => μ z / μ x
  have hpos := invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr x
  have hnorm := invariantENNWeight_normalize K μ hμ x (ne_of_gt hpos) (hfinite x)
  have hν : InvariantENNWeight K ν := hnorm.1
  have hR : InvariantENNWeight K R :=
    sourceChain_meanVisits_invariant_of_recurrent L x
      (canonicalSourceLawFrom_initial_self K hK x) hrec
  have hdom : ∀ z, R z ≤ ν z :=
    canonicalReturnOccupation_le_invariant_ratio K hK μ hμ hfinite hnonzero hirr x
  have hRfinite : ∀ z, R z ≠ ⊤ := by
    intro z
    exact ne_top_of_le_ne_top (ENNReal.div_ne_top (hfinite z) (ne_of_gt hpos)) (hdom z)
  have hres := invariantENNWeight_residual K ν R hν hR hdom hRfinite
  have hxzero : ν x - R x = 0 := by
    have hRx : R x = 1 := sourceChain_meanVisits_self L x
      (canonicalSourceLawFrom_initial_self K hK x)
    change μ x / μ x - R x = 0
    rw [hnorm.2, hRx, tsub_self]
  have hzero := subinvariantENNWeight_eq_zero_of_zero_at_irreducible K
    (fun z => ν z - R z) (fun z => (hres z).le) x hxzero hirr y
  exact le_antisymm (tsub_eq_zero_iff_le.mp hzero) (hdom y)

/-- The source identity `μ(y)=μ(x) μₓ(y)` for every source invariant measure
in the recurrent irreducible case. -/
theorem invariantWeight_eq_scaled_canonicalReturnOccupation [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hfinite : ∀ y, μ y ≠ ⊤) (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x : E)
    (hrec : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      ∃ n : ℕ, 0 < n ∧ ω n = x) (y : E) :
    μ y = μ x * canonicalReturnOccupationWeight K hK x y := by
  have hpos := invariantENNWeight_pos_of_irreducible K μ hμ hnonzero hirr x
  rw [← invariant_ratio_eq_canonicalReturnOccupation_of_recurrent K hK μ hμ
    hfinite hnonzero hirr x hrec y]
  exact (ENNReal.mul_div_cancel (ne_of_gt hpos) (hfinite x)).symm

end ProSto.Markov
