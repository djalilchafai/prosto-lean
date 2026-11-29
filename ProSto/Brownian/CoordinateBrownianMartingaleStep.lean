import Mathlib.Probability.ConditionalExpectation

/-!
# Coordinate martingale calculation for Brownian motion

Source: `ch-brownien.tex`, proof of `bmdm`, item (i), lines 443–448. The
course uses independence of the increment `B_t^j-B_s^j` from `ℱ_s` and its
zero mean to identify its conditional expectation as zero, then writes
`B_t^j=(B_t^j-B_s^j)+B_s^j` and pulls out the `ℱ_s`-measurable starting value.
The formal input is a sigma-algebra under which the increment is strongly
measurable and which is independent of `ℱ_s`; this sufficient condition is
explicit, though the signature does not require it to be exactly the generated
sigma-algebra. The centered integral is explicit. Integrability of
the increment, starting value, and endpoint is also explicit. This is a
single-coordinate conditional-expectation step, not the construction of a
Brownian motion or a formalization of all of `bmdm`.
-/

open MeasureTheory
open ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Brownian

/-- For one Brownian coordinate, independent centered increments imply the
conditional-mean identity `E[B_t | ℱ_s] = B_s`. `mIncrement` is an
independent sigma-algebra under which the increment is strongly measurable. -/
theorem coordinate_conditional_expectation_of_independent_increment
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Bs Bt : Ω → ℝ)
    (hBs_meas : StronglyMeasurable[m] Bs)
    (hBs_int : Integrable Bs μ)
    (hIncrement_int : Integrable (fun ω => Bt ω - Bs ω) μ)
    (mIncrement : MeasurableSpace Ω)
    (hIncrement_le : mIncrement ≤ mΩ)
    (hIncrement_sm : StronglyMeasurable[mIncrement] (fun ω => Bt ω - Bs ω))
    (hIndependent : Indep mIncrement m μ)
    (hCentered : ∫ ω, (Bt ω - Bs ω) ∂μ = 0) :
    μ[Bt | m] =ᵐ[μ] Bs := by
  have hIncrement_ce :
      μ[(fun ω => Bt ω - Bs ω) | m] =ᵐ[μ] fun _ => 0 := by
    have h := condExp_indep_eq hIncrement_le hm hIncrement_sm hIndependent
    simpa [hCentered] using h
  have hBs_ce : μ[Bs | m] = Bs :=
    condExp_of_stronglyMeasurable hm hBs_meas hBs_int
  have hsum_ce := condExp_add hIncrement_int hBs_int m
  have hBt_eq : (fun ω => Bt ω) =
      fun ω => (Bt ω - Bs ω) + Bs ω := by
    funext ω
    ring
  have hsum_to_Bs : μ[(fun ω => Bt ω - Bs ω) + Bs | m] =ᵐ[μ] Bs := by
    filter_upwards [hsum_ce, hIncrement_ce] with ω hsum hIncrement
    change μ[(fun ω => Bt ω - Bs ω) + Bs | m] ω =
      μ[fun ω => Bt ω - Bs ω | m] ω + μ[Bs | m] ω at hsum
    rw [hIncrement, congrFun hBs_ce ω] at hsum
    simpa using hsum
  have hBt_eq_sum : (fun ω => Bt ω) = (fun ω => Bt ω - Bs ω) + Bs := by
    funext ω
    simp only [Pi.add_apply]
    ring
  exact (condExp_congr_ae
    (Filter.Eventually.of_forall fun ω => congrFun hBt_eq_sum ω)).trans hsum_to_Bs

end ProSto.Brownian
