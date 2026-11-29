import ProSto.Gaussian.WickFullSourceTheorem
import ProSto.Brownian.BmFourierLaplaceMgfUniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! The archived converse to Wick's formula, French lines 673–683. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace ProSto.Gaussian

private theorem lintegral_cosh_series {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (hm : Measurable Y)
    (hi : ∀ k : ℕ, Integrable (fun ω => Y ω ^ (2*k)) P) (c : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.cosh (c * Y ω)) ∂P) =
      ∑' k : ℕ, ENNReal.ofReal ((c ^ (2*k) / (2*k).factorial) *
        ∫ ω, Y ω ^ (2*k) ∂P) := by
  let B (k : ℕ) (ω : Ω) := (c * Y ω) ^ (2*k) / (2*k).factorial
  have hpos (k : ℕ) (ω : Ω) : 0 ≤ B k ω := by
    dsimp [B]
    rw [pow_mul]
    positivity
  have hB (k : ℕ) : B k = fun ω => (c ^ (2*k) / (2*k).factorial) * Y ω ^ (2*k) := by
    funext ω
    simp only [B, mul_pow]
    ring
  have hs (ω : Ω) : ENNReal.ofReal (Real.cosh (c * Y ω)) = ∑' k, ENNReal.ofReal (B k ω) := by
    rw [Real.cosh_eq_tsum]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => hpos k ω) (Real.hasSum_cosh _).summable
  rw [lintegral_congr hs, lintegral_tsum (fun k => by dsimp [B]; fun_prop)]
  apply tsum_congr
  intro k
  have hint : Integrable (B k) P := hB k ▸ (hi k).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hpos k)),
    hB, integral_const_mul]

private theorem exp_integrable_of_cosh {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hm : Measurable Y) {c : ℝ}
    (hi : Integrable (fun ω => Real.cosh (c * Y ω)) P) :
    Integrable (fun ω => Real.exp (c * Y ω)) P := by
  apply (hi.const_mul 2).mono' (by fun_prop)
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.cosh_eq]
  linarith [Real.exp_pos (-(c * Y ω))]

private theorem mgf_eq_cosh_of_symmetry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hm : Measurable Y) (hs : IdentDistrib Y (fun ω => -Y ω) P P)
    (c : ℝ) (hi : Integrable (fun ω => Real.cosh (c * Y ω)) P) :
    mgf Y P c = ∫ ω, Real.cosh (c * Y ω) ∂P := by
  have hp := exp_integrable_of_cosh hm hi
  have hn := (hs.comp (show Measurable (fun y : ℝ => Real.exp (c*y)) by fun_prop))
  have hneg : Integrable (fun ω => Real.exp (-(c*Y ω))) P := by
    simpa [Function.comp_def] using hn.integrable_snd (by simpa [Function.comp_def] using hp)
  have he := hn.integral_eq
  simp only [Function.comp_apply, mul_neg] at he
  simp only [mgf, Real.cosh_eq]
  rw [integral_div, integral_add hp hneg, ← he]
  ring

/-- Scalar moment determinacy for a symmetric variable with centered normal even moments.
Integrating the positive cosh series proves exponential integrability as part of the argument. -/
private theorem gaussian_of_symmetric_even_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hm : Measurable Y)
    (hs : IdentDistrib Y (fun ω => -Y ω) P P) (v : ℝ≥0)
    (hi : ∀ k : ℕ, Integrable (fun ω => Y ω ^ (2*k)) P)
    (he : ∀ k : ℕ, (∫ ω, Y ω ^ (2*k) ∂P) = ∫ z, z ^ (2*k) ∂gaussianReal 0 v) :
    HasLaw Y (gaussianReal 0 v) P := by
  let G := gaussianReal 0 v
  have hsym : IdentDistrib (id : ℝ → ℝ) (fun z => -z) G G :=
    ⟨aemeasurable_id, measurable_neg.aemeasurable, by simp [G, gaussianReal_map_neg]⟩
  apply ProSto.Brownian.source_gaussian_law_of_mgf P Y hm.aemeasurable
  intro c
  have hiG : Integrable (fun z : ℝ => Real.cosh (c*z)) G := by
    have h₁ := integrable_exp_mul_gaussianReal (μ := 0) (v := v) c
    have h₂ := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-c)
    simpa [Real.cosh_eq, neg_mul, G] using (h₁.add h₂).div_const 2
  have hmomentG (k : ℕ) : Integrable (fun z : ℝ => z ^ (2*k)) G :=
    integrable_pow_of_mem_interior_integrableExpSet (by simp [G]) (2*k)
  have hL : (∫⁻ ω, ENNReal.ofReal (Real.cosh (c*Y ω)) ∂P) =
      ∫⁻ z, ENNReal.ofReal (Real.cosh (c*z)) ∂G := by
    rw [lintegral_cosh_series P Y hm hi c]
    simpa only [id_eq, he, G] using (lintegral_cosh_series G id measurable_id hmomentG c).symm
  have hfinite := hiG.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hfinite
  simp only [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)] at hfinite
  have hiY : Integrable (fun ω => Real.cosh (c*Y ω)) P := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)] using hL.trans_lt hfinite
  have hI := congrArg ENNReal.toReal hL
  rw [← ofReal_integral_eq_lintegral_ofReal hiY (.of_forall fun _ => (Real.cosh_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hiG (.of_forall fun _ => (Real.cosh_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.cosh_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.cosh_pos _).le)] at hI
  rw [mgf_eq_cosh_of_symmetry hm hs c hiY, hI]
  change (∫ z, Real.cosh (c * id z) ∂G) = _
  rw [← mgf_eq_cosh_of_symmetry measurable_id hsym c hiG]
  exact congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) c

/-- The original symmetric, finite-moment vector satisfying the Wick product formula
has the centered Gaussian law of its own covariance, including singular covariance. -/
theorem archived_wick_converse {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → EuclideanSpace ℝ d)
    (hm : Measurable X) (hs : IdentDistrib X (fun ω => -X ω) P P)
    (hi : ∀ m (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      Integrable (fun ω => ∏ i, f i (X ω)) P)
    (hw : ∀ n (f : Fin (2*n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      (∫ ω, ∏ i, f i (X ω) ∂P) = ∑ A : WickPairing (2*n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P)) :
    HasLaw X (multivariateGaussian 0 (gaussianCovarianceMatrix (P.map X))) P := by
  have htest : GaussianScalarTests (P.map X) := by
    intro t
    let L := (innerSL ℝ t)
    let Y := fun ω => L (X ω)
    let v := (∫ ω, Y ω ^ 2 ∂P).toNNReal
    have hv : (v : ℝ) = ∫ ω, Y ω ^ 2 ∂P := Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)
    have hsym : IdentDistrib Y (fun ω => -Y ω) P P := by
      simpa [Y, Function.comp_def] using hs.comp L.measurable
    have hint (k : ℕ) : Integrable (fun ω => Y ω ^ (2*k)) P := by
      simpa [Y] using hi (2*k) (fun _ => L.toLinearMap)
    have hmoment (k : ℕ) : (∫ ω, Y ω ^ (2*k) ∂P) = ∫ z, z ^ (2*k) ∂gaussianReal 0 v := by
      have h := hw k (fun _ => L.toLinearMap)
      have hweight (A : WickPairing (2*k)) :
          wickPairingWeight A (fun _ _ => ∫ ω, Y ω * Y ω ∂P) = (v : ℝ)^k := by
        unfold wickPairingWeight
        rw [Finset.prod_congr rfl (g := fun _ => (v : ℝ)) (fun b hb => by
          have hb' : b.Nonempty := Finset.card_pos.mp (by rw [A.prop b hb]; decide)
          simp [hb', hv, sq])]
        simp [wickPairing_card_parts]
      change (∫ ω, ∏ _ : Fin (2*k), Y ω ∂P) =
        ∑ A : WickPairing (2*k), wickPairingWeight A (fun _ _ => ∫ ω, Y ω * Y ω ∂P) at h
      simpa [hweight, wickPairing_card, wick_gaussianReal_even_moment] using h
    have hl := gaussian_of_symmetric_even_moments P Y (L.measurable.comp hm) hsym v hint hmoment
    exact ⟨0, v, by rw [Measure.map_map (by fun_prop) hm]; exact hl.map_eq⟩
  have hmean := hs.integral_eq
  rw [integral_neg] at hmean
  have hz : (∫ ω, X ω ∂P) = 0 := by
    ext i
    have he := congrArg (fun z : EuclideanSpace ℝ d => z i) hmean
    simp only [PiLp.neg_apply] at he
    change _ = (0 : ℝ)
    linarith
  have h := gaussianScalarTests_characteristic htest
  rw [integral_map hm.aemeasurable (by fun_prop), hz] at h
  exact ⟨hm.aemeasurable, gaussianCharacteristic_canonicalLaw h⟩

/-- Every mixed linear-form moment agrees with that of the centered Gaussian having
the covariance matrix of the original vector. -/
theorem archived_wick_mixed_moments {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → EuclideanSpace ℝ d)
    (hm : Measurable X) (hs : IdentDistrib X (fun ω => -X ω) P P)
    (hi : ∀ m (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      Integrable (fun ω => ∏ i, f i (X ω)) P)
    (hw : ∀ n (f : Fin (2*n) → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)),
      (∫ ω, ∏ i, f i (X ω) ∂P) = ∑ A : WickPairing (2*n),
        wickPairingWeight A (fun i j => ∫ ω, f i (X ω) * f j (X ω) ∂P))
    (m : ℕ) (f : Fin m → (EuclideanSpace ℝ d →ₗ[ℝ] ℝ)) :
    (∫ ω, ∏ i, f i (X ω) ∂P) =
      ∫ z, ∏ i, f i z ∂multivariateGaussian 0 (gaussianCovarianceMatrix (P.map X)) := by
  exact (archived_wick_converse P X hm hs hi hw).integral_comp
    (show Continuous (fun z => ∏ i, f i z) from continuous_finsetProd _ fun i _ =>
      (f i).continuous_of_finiteDimensional).aestronglyMeasurable

end ProSto.Gaussian
