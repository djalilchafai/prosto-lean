import ProSto.Poisson.PpsLongTimePoissonStrongLaw
import ProSto.Poisson.PpsPoissonUnitMoments
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Discrete and continuous strong laws for Poisson counts

Source: `ch-poisson.tex`, theorem `pps-lgn-tlc`, lines 985–992. The first
result applies Mathlib's iid strong law to the unit increments and the source's
telescoping count decomposition. The second applies the integer-part squeeze
to a monotone real-time count process. Independence, identical distribution,
integrability, the Poisson mean, the telescoping decomposition, monotonicity,
and agreement of real and integer time are explicit interfaces for the
process-specific `pps-carac` argument.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace ProSto.Poisson

/-- Discrete strong law for the unit increments. `hDecomp` is the source's
representation of the integer-time count as its initial value plus the sum of
unit increments. -/
theorem ae_tendsto_integer_count_ratio_of_iid_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (N : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (ell : ℝ)
    (hNzero : N 0 =ᵐ[μ] fun _ => 0)
    (hDecomp : ∀ n, N n = fun ω => N 0 ω + ∑ k ∈ Finset.range n, X k ω)
    (hRate : 0 ≤ ell)
    (hLaw : ∀ i, HasLaw (X i) (realPoissonUnitLaw (Real.toNNReal ell)) μ)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => N n ω / (n : ℝ)) atTop (𝓝 ell) := by
  have hIdent : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    (hLaw i).identDistrib (hLaw 0)
  have hIntegrable : Integrable (X 0) μ :=
    (hLaw 0).integrable (integrable_id_realPoissonUnitLaw (Real.toNNReal ell))
  have hMean : μ[X 0] = ell := by
    calc
      μ[X 0] = ∫ x, x ∂realPoissonUnitLaw (Real.toNNReal ell) :=
        (hLaw 0).integral_eq
      _ = (Real.toNNReal ell : ℝ) := integral_id_realPoissonUnitLaw _
      _ = ell := Real.coe_toNNReal ell hRate
  have hSLLN := ProbabilityTheory.strong_law_ae_real X hIntegrable hIndep hIdent
  have hDecompAE : ∀ᵐ ω ∂μ, ∀ n,
      N n ω = ∑ k ∈ Finset.range n, X k ω := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hNzero] with ω hzero
    have hzero' : N 0 ω = 0 := by simpa using hzero
    simp [hDecomp n, hzero']
  filter_upwards [hSLLN, hDecompAE] with ω hω hωdecomp
  have hfun : (fun n : ℕ => N n ω / (n : ℝ)) =
      fun n => (∑ k ∈ Finset.range n, X k ω) / (n : ℝ) := by
    funext n
    rw [hωdecomp n]
  rw [hfun]
  simpa [hMean] using hω

/-- Almost-sure continuous-parameter squeeze with explicit process and
increment-law interfaces. This is the source's monotonicity plus integer-part
argument; it does not assume the continuous-time conclusion. -/
theorem ae_tendsto_continuous_count_ratio_of_iid_increments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Nreal : ℝ≥0 → Ω → ℝ) (Nnat : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (ell : ℝ)
    (hRestriction : ∀ n : ℕ, Nreal (n : ℝ≥0) = Nnat n)
    (hMono : ∀ᵐ ω ∂μ, Monotone (fun t : ℝ≥0 => Nreal t ω))
    (hNzero : Nnat 0 =ᵐ[μ] fun _ => 0)
    (hDecomp : ∀ n, Nnat n = fun ω => Nnat 0 ω + ∑ k ∈ Finset.range n, X k ω)
    (hRate : 0 ≤ ell)
    (hLaw : ∀ i, HasLaw (X i) (realPoissonUnitLaw (Real.toNNReal ell)) μ)
    (hIndep : Pairwise (fun i j => IndepFun (X i) (X j) μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 => Nreal t ω / (t : ℝ)) atTop (𝓝 ell) := by
  have hDiscrete := ae_tendsto_integer_count_ratio_of_iid_increments
    Nnat X ell hNzero hDecomp hRate hLaw hIndep
  filter_upwards [hMono, hDiscrete] with ω hmono hdiscrete
  apply tendsto_ratio_atTop_of_monotone_nnreal (fun t => Nreal t ω) ell hmono
  have hseq : (fun n : ℕ => Nreal (n : ℝ≥0) ω / (n : ℝ)) =
      fun n => Nnat n ω / (n : ℝ) := by
    funext n
    rw [hRestriction n]
  simpa only [hseq] using hdiscrete

end ProSto.Poisson
