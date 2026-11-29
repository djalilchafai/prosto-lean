import ProSto.Brownian.ConditionalProductExpansion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional product calculation for Brownian martingales

Source: `ch-brownien.tex`, proof of `bmdm`, item (ii), lines 458–466. The
course first identifies the conditional expectation of the product of the
two increments as `(t-s) 1_{j=k}`, then expands the endpoint product and
conditions each term. This module formalizes that final conditioning step.
To keep the probabilistic input explicit, the increment-product conditional
expectation and the two endpoint conditional means are hypotheses, supplied
by the preceding displayed calculations in the text. We derive the mixed-term
conditional expectations using Mathlib's pull-out property, and use
conditional-expectation linearity on the displayed expansion. This is only
the conditional-calculation step; it does not derive the increment covariance
or the Brownian martingale properties from a Brownian-motion structure.
-/

open MeasureTheory

namespace ProSto.Brownian

/-- The last conditional-expectation calculation in `bmdm` (ii): from the
conditional increment covariance and conditional means, the centered endpoint
product has conditional expectation `A * B - s * δ`. The scalar `δ` is the
indicator `1_{j=k}`. -/
theorem conditional_centered_endpoint_product
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (EJ EK A B : Ω → ℝ) (s t δ : ℝ)
    (hA : StronglyMeasurable[m] A) (hB : StronglyMeasurable[m] B)
    (hEJ_int : Integrable EJ μ) (hEK_int : Integrable EK μ)
    (hInc_int : Integrable (fun ω => (EJ ω - A ω) * (EK ω - B ω)) μ)
    (hCross1_int : Integrable (fun ω => EJ ω * B ω) μ)
    (hCross2_int : Integrable (fun ω => A ω * EK ω) μ)
    (hBase_int : Integrable (fun ω => A ω * B ω) μ)
    (hQ_int : Integrable (fun _ : Ω => t * δ) μ)
    (hEJ_ce : μ[EJ | m] =ᵐ[μ] A)
    (hEK_ce : μ[EK | m] =ᵐ[μ] B)
    (hInc_ce : μ[(fun ω => (EJ ω - A ω) * (EK ω - B ω)) | m]
      =ᵐ[μ] fun _ => (t - s) * δ) :
    μ[(fun ω => EJ ω * EK ω - t * δ) | m]
      =ᵐ[μ] fun ω => A ω * B ω - s * δ := by
  let inc : Ω → ℝ := fun ω => (EJ ω - A ω) * (EK ω - B ω)
  let cross1 : Ω → ℝ := fun ω => EJ ω * B ω
  let cross2 : Ω → ℝ := fun ω => A ω * EK ω
  let base : Ω → ℝ := fun ω => A ω * B ω
  let correction : Ω → ℝ := fun _ => t * δ
  let expanded : Ω → ℝ := fun ω =>
    inc ω + cross1 ω + cross2 ω - base ω - correction ω

  have hpointwise : (fun ω => EJ ω * EK ω - t * δ) = expanded := by
    funext ω
    dsimp [expanded, inc, cross1, cross2, base, correction]
    exact endpoint_product_eq_increment_expansion
      (EJ ω) (EK ω) (A ω) (B ω) (t * δ)

  have hcross1_ce : μ[cross1 | m] =ᵐ[μ] fun ω => A ω * B ω := by
    have h := condExp_mul_of_stronglyMeasurable_right hB hCross1_int hEJ_int
    filter_upwards [hEJ_ce, h] with ω hMean hPull
    change μ[cross1 | m] ω = μ[EJ | m] ω * B ω at hPull
    rw [hMean] at hPull
    simpa [cross1] using hPull
  have hcross2_ce : μ[cross2 | m] =ᵐ[μ] fun ω => A ω * B ω := by
    have h := condExp_mul_of_stronglyMeasurable_left hA hCross2_int hEK_int
    filter_upwards [hEK_ce, h] with ω hMean hPull
    change μ[cross2 | m] ω = A ω * μ[EK | m] ω at hPull
    rw [hMean] at hPull
    simpa [cross2] using hPull
  have hbase_ce : μ[base | m] =ᵐ[μ] base := by
    have h := condExp_of_stronglyMeasurable hm (hA.mul hB)
      (show Integrable (fun ω => A ω * B ω) μ from hBase_int)
    exact Filter.Eventually.of_forall (fun ω => congrFun h ω)
  have hcorrection_ce : μ[correction | m] =ᵐ[μ] correction := by
    have h := condExp_const (μ := μ) hm (t * δ)
    exact Filter.Eventually.of_forall (fun ω => by simpa [correction] using congrFun h ω)

  have hlinear : μ[expanded | m] =ᵐ[μ]
      (fun ω => μ[inc | m] ω + μ[cross1 | m] ω + μ[cross2 | m] ω -
        μ[base | m] ω - μ[correction | m] ω) := by
    have hAdd1 := condExp_add hInc_int hCross1_int m
    have hsum12 : Integrable ((fun ω => inc ω) + (fun ω => cross1 ω)) μ :=
      hInc_int.add hCross1_int
    have hsum3 : Integrable (((fun ω => inc ω) + (fun ω => cross1 ω)) +
        (fun ω => cross2 ω)) μ := hsum12.add hCross2_int
    have hsub1 : Integrable ((((fun ω => inc ω) + (fun ω => cross1 ω)) +
        (fun ω => cross2 ω)) - (fun ω => base ω)) μ := hsum3.sub hBase_int
    have hAdd2 := condExp_add hsum12 hCross2_int m
    have hSub1 := condExp_sub hsum3 hBase_int m
    have hSub2 := condExp_sub hsub1 hQ_int m
    filter_upwards [hAdd1, hAdd2, hSub1, hSub2] with ω h1 h2 h3 h4
    have hfun : expanded = ((((fun ω => inc ω) + (fun ω => cross1 ω)) +
        (fun ω => cross2 ω)) - (fun ω => base ω)) - correction := by
      funext x
      rfl
    have h1' : μ[(fun ω => inc ω) + (fun ω => cross1 ω) | m] ω =
        (μ[fun ω => inc ω | m] + μ[fun ω => cross1 ω | m]) ω := by
      simpa [inc, cross1] using h1
    have h2' : μ[((fun ω => inc ω) + (fun ω => cross1 ω)) +
        (fun ω => cross2 ω) | m] ω =
        (μ[(fun ω => inc ω) + (fun ω => cross1 ω) | m] +
          μ[fun ω => cross2 ω | m]) ω := by
      simpa [cross2] using h2
    have h3' : μ[(((fun ω => inc ω) + (fun ω => cross1 ω)) +
        (fun ω => cross2 ω)) - (fun ω => base ω) | m] ω =
        (μ[((fun ω => inc ω) + (fun ω => cross1 ω)) +
          (fun ω => cross2 ω) | m] - μ[fun ω => base ω | m]) ω := by
      simpa [base] using h3
    rw [hfun]
    change μ[((((fun ω => inc ω) + (fun ω => cross1 ω)) +
      (fun ω => cross2 ω)) - (fun ω => base ω)) - correction | m] ω = _
    rw [h4]
    simp only [Pi.sub_apply]
    rw [h3']
    simp only [Pi.sub_apply]
    rw [h2']
    simp only [Pi.add_apply]
    rw [h1']
    rfl

  have hresult : μ[expanded | m] =ᵐ[μ] fun ω => A ω * B ω - s * δ := by
    filter_upwards [hlinear, hInc_ce, hcross1_ce, hcross2_ce,
      hbase_ce, hcorrection_ce] with ω hlin hInc hC1 hC2 hBase hQ
    rw [hlin, hInc, hC1, hC2, hBase, hQ]
    ring
  exact (condExp_congr_ae (Filter.Eventually.of_forall fun ω => congrFun hpointwise ω)).trans hresult

end ProSto.Brownian
