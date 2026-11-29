import ProSto.Markov.InvariantWeightAlgebra
import ProSto.Markov.GreenPotentialFirstHit

/-!
# The dominated-convergence step for transient invariant measures

Source: `ch-markov.tex:inv-irr`, lines 1881–1888. The course uses finite Green
potential to deduce decay of every transition entry, then dominated convergence
against a hypothetical finite invariant measure. This module proves exactly
that analytical stage, with Green finiteness explicit. It does not assume the
conclusion that the invariant measure is infinite, nor identify transience
with Green finiteness; the latter probabilistic bridge remains separate.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Every right power of stochastic rows is stochastic. -/
theorem countableKernelPower_row_sum [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (n : ℕ) (x : E) :
    (∑' y, countableKernelPower K n x y) = 1 := by
  induction n with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change (∑' y, ∑' z, countableKernelPower K n x z * K z y) = 1
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left, hK, mul_one]
    exact ih

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Stochastic transition powers are dominated by the constant one. -/
theorem countableKernelPower_le_one [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (n : ℕ) (x y : E) :
    countableKernelPower K n x y ≤ 1 := by
  rw [← countableKernelPower_row_sum K hK n x]
  exact ENNReal.le_tsum y

omit [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Finite Green potential gives the pointwise transition decay used in the
source's transient-case proof. -/
theorem countableKernelPower_tendsto_zero_of_green_finite [DecidableEq E]
    (K : E → E → ℝ≥0∞) (x y : E) (hgreen : kernelGreenPotential K x y ≠ ⊤) :
    Tendsto (fun n => countableKernelPower K n x y) atTop (𝓝 0) := by
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hgreen

omit [Countable E] in
/-- The weighted countable-state integral is its singleton-weighted sum. -/
private theorem lintegral_weighted_diracs (μ f : E → ℝ≥0∞) :
    (∫⁻ z, f z ∂Measure.sum (fun z => μ z • Measure.dirac z)) =
      ∑' z, f z * μ z := by
  rw [lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- Dominated convergence forces zero invariant mass at an incoming column
whose Green potential is finite, provided total mass is finite. -/
theorem invariantWeight_zero_of_finite_total_and_incoming_green_finite [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hfinite : (∑' z, μ z) ≠ ⊤)
    (y : E) (hgreen : ∀ x, kernelGreenPotential K x y ≠ ⊤) : μ y = 0 := by
  let m : Measure E := Measure.sum (fun z => μ z • Measure.dirac z)
  have hbound : (∫⁻ _ : E, (1 : ℝ≥0∞) ∂m) ≠ ⊤ := by
    rw [lintegral_weighted_diracs]
    simpa using hfinite
  have hlim : Tendsto (fun n => ∫⁻ z, countableKernelPower K n z y ∂m)
      atTop (𝓝 (∫⁻ _ : E, (0 : ℝ≥0∞) ∂m)) :=
    tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
      (fun n => measurable_of_countable _)
      (fun n => Filter.Eventually.of_forall (fun z => countableKernelPower_le_one K hK n z y))
      hbound (Filter.Eventually.of_forall (fun z =>
        countableKernelPower_tendsto_zero_of_green_finite K z y (hgreen z)))
  have hint : ∀ n, (∫⁻ z, countableKernelPower K n z y ∂m) = μ y := by
    intro n
    rw [lintegral_weighted_diracs]
    exact invariantENNWeight_kernelPower K μ hμ n y
  simp only [hint, lintegral_zero] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Consequently, an irreducible kernel with finite incoming Green
potentials admits no nonzero invariant measure of finite total mass. This
is the source transient conclusion once its preceding Green characterization
of transience has been instantiated on the genuine chain. -/
theorem invariantWeight_total_eq_top_of_green_finite [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (hgreen : ∀ x y, kernelGreenPotential K x y ≠ ⊤) :
    (∑' z, μ z) = ⊤ := by
  by_contra hfinite
  obtain ⟨y, hy⟩ := hnonzero
  have hzero := invariantWeight_zero_of_finite_total_and_incoming_green_finite
    K hK μ hμ hfinite y (fun x => hgreen x y)
  exact (ne_of_gt (invariantENNWeight_pos_of_irreducible K μ hμ ⟨y, hy⟩ hirr y)) hzero

end ProSto.Markov
