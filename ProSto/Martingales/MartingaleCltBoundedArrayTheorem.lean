import ProSto.Martingales.MartingaleCltCharacteristicLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Active `tlcmart`: under the alternative obtained by the actual source
localization, the derived characteristic functions yield actual convergence
in distribution. There is no independent-increment assumption. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleClt_bounded_array_theorem
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n j, StronglyMeasurable[ℱ n (j+1)] (X n j))
    (hX2 : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, P[X n j | ℱ n j] =ᵐ[P] 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hV : TendstoInMeasure P (martingaleCltArrayVariance P ℱ X) atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => martingaleCltPrefix (fun k => X n k ω) n)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
  have hSm (n : ℕ) : Measurable (fun ω => martingaleCltPrefix (fun k => X n k ω) n) :=
    (martingaleClt_prefix_measurable (ℱ n) (X n) (hXs n) n).mono ((ℱ n).le n) le_rfl
  apply (tendstoInDistribution_iff_tendsto_charFun (fun n => (hSm n).aemeasurable) measurable_id.aemeasurable).mpr
  intro t
  have hcf (n : ℕ) : charFun (P.map (fun ω => martingaleCltPrefix (fun k => X n k ω) n)) t =
      ∫ ω, Complex.exp ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I) ∂P := by
    rw [charFun_apply_real,integral_map (hSm n).aemeasurable (by fun_prop)]
    apply integral_congr_ae
    exact .of_forall fun ω => by simp only [Complex.ofReal_mul]
  have hg : charFun ((gaussianReal 0 1).map id) t = Complex.exp (-((t^2/2 : ℝ) : ℂ)) := by
    rw [Measure.map_id,charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hg]
  simpa only [hcf] using
    martingaleClt_characteristic_integral_limit P ℱ X hXs hX2 hmean C hC hbound hV hL t

end ProSto.Martingales
