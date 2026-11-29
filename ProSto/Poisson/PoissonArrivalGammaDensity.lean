import ProSto.Poisson.PoissonArrivalGammaLaw
import Mathlib.Probability.CDF

/-! Source `stato` (ii): the printed integer-shape Gamma density of the
actual arrivals. The strict-positive support differs from Mathlib's version
only at zero, a Lebesgue-null endpoint. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonArrivalGammaDensity (rate : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  rate ^ (n+1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(rate*x))

theorem poisson_gammaPDFReal_integer (rate : ℝ) (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    gammaPDFReal ((n : ℝ)+1) rate x = poissonArrivalGammaDensity rate n x := by
  rw [gammaPDFReal, ite_eq_left hx, Real.Gamma_nat_eq_factorial]
  rw [show (n : ℝ)+1-1 = n by ring, Real.rpow_natCast]
  rw [show (n : ℝ)+1 = ((n+1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rfl

/-- The source's strict-support density defines exactly the Gamma measure. -/
theorem poisson_arrival_gamma_strict_density (rate : ℝ) (n : ℕ) :
    gammaMeasure ((n : ℝ)+1) rate =
      volume.withDensity (fun x => ENNReal.ofReal
        (if 0 < x then poissonArrivalGammaDensity rate n x else 0)) := by
  unfold gammaMeasure
  apply withDensity_congr_ae
  have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hz] with x hx
  by_cases hpos : 0 < x
  · simp only [gammaPDF, ite_eq_left hpos, poisson_gammaPDFReal_integer rate n x hpos.le]
  · have hneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hx
    simp only [gammaPDF_of_neg hneg, ite_eq_right hpos, ENNReal.ofReal_zero]

/-- Actual arrival law with exactly the density printed in `stato` (ii). -/
theorem sourcePoisson_arrival_has_printed_gamma_density
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) (n : ℕ) :
    P.map (fun ω => sourcePoissonArrival (fun i => E i ω) (n+1)) =
      volume.withDensity (fun x => ENNReal.ofReal
        (if 0 < x then poissonArrivalGammaDensity rate n x else 0)) := by
  rw [(sourcePoisson_arrival_gamma_law P E rate hr hlaw hind n).map_eq,
    poisson_arrival_gamma_strict_density]

end ProSto.Poisson
