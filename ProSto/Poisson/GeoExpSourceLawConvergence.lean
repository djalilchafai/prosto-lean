import ProSto.Poisson.GeoExpSourceCharacteristicLimit
import ProSto.Poisson.GeoExpSourceExponentialCharacteristic
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# The actual source geometric-to-exponential law limit

The printed proof permits Fourier or Laplace transforms. Here the geometric
series and exponential density give the characteristic functions explicitly;
Lévy then gives actual weak convergence of the original scaled laws.
Index k denotes the source n=k+1, so there is no artificial constraint at n=0.
-/
open MeasureTheory ProbabilityTheory Complex Filter Topology
noncomputable section
namespace ProSto.Poisson

def sourceExponentialProbabilityLaw (rate : ℝ) (hrate : 0 < rate) : ProbabilityMeasure ℝ :=
  ⟨expMeasure rate, isProbabilityMeasure_expMeasure hrate⟩

private theorem sourceGeoExp_multiply_denominator (p z N : ℂ) (hN : N ≠ 0) :
    p * Complex.exp z / (1 - (1-p) * Complex.exp z) =
      (N*p*Complex.exp z) / (N*(1-Complex.exp z) + N*p*Complex.exp z) := by
  have hd : N*(1-Complex.exp z) + N*p*Complex.exp z = N*(1-(1-p)*Complex.exp z) := by ring
  rw [hd, mul_assoc N p]
  exact (mul_div_mul_left _ _ hN).symm

theorem sourceScaledPositiveGeometric_charFun_tendsto (p : ℕ → unitInterval)
    (hp0 : ∀ n, (0 : ℝ) < p n) (hp1 : ∀ n, (p n : ℝ) < 1)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate)) (ξ : ℝ) :
    Tendsto (fun n : ℕ => charFun (sourceScaledPositiveGeometric (p n) (n+1)) ξ)
      atTop (𝓝 (charFun (expMeasure rate) ξ)) := by
  rw [source_expMeasure_charFun rate hrate ξ]
  have hh := sourceGeoExp_characteristic_fraction_tendsto p rate hrate hnp ξ
  apply hh.congr'
  exact Filter.Eventually.of_forall fun n => by
    dsimp only
    rw [sourceScaledPositiveGeometric_charFun (p n) (hp0 n) (hp1 n) (n+1) ξ]
    push_cast
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    exact (sourceGeoExp_multiply_denominator (p n : ℂ) ((ξ : ℂ)/((n : ℂ)+1)*I)
      ((n : ℂ)+1) hn).symm

/-- The source law limit, for the literal positive-integer geometric law and
positive source index n=k+1, with only np_n→rate and p_n in (0,1). -/
theorem geoexp_contraction_source (p : ℕ → unitInterval)
    (hp0 : ∀ n, (0 : ℝ) < p n) (hp1 : ∀ n, (p n : ℝ) < 1)
    (rate : ℝ) (hrate : 0 < rate)
    (hnp : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (sourceScaledPositiveGeometric (p n) (n+1)).toProbabilityMeasure)
      atTop (𝓝 (sourceExponentialProbabilityLaw rate hrate)) := by
  let : IsProbabilityMeasure (expMeasure rate) := isProbabilityMeasure_expMeasure hrate
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  exact sourceScaledPositiveGeometric_charFun_tendsto p hp0 hp1 rate hrate hnp ξ

/-- Identification with the source's rescaling of the actual N*-geometric
law (Mathlib's failure-count law is first shifted by one). -/
theorem sourceScaledPositiveGeometric_eq_positive_law (p : unitInterval) (n : ℕ) :
    sourceScaledPositiveGeometric p n =
      (Measure.map Nat.succ (geometricMeasure p)).map (fun k : ℕ => (k : ℝ)/n) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  unfold sourceScaledPositiveGeometric
  congr 1
  funext k
  simp

end ProSto.Poisson
