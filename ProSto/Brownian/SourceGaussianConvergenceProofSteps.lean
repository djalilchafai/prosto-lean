import ProSto.Gaussian.GvecFullSourceTheorem

/-! Intermediate characteristic functions, power bounds and probability convergence in
the proof of the Gaussian convergence lemma, Brownian lines 1432–1448. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix InnerProductSpace
open scoped ENNReal
open ProSto.Gaussian

noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
local notation "V" d => EuclideanSpace ℝ (Fin d)

/-- The source characteristic exponent evaluated at frequency t. -/
def gaussianParameterCharacteristic (t m : V d) (K : Matrix (Fin d) (Fin d) ℝ) : ℂ :=
  Complex.exp (inner ℝ t m * Complex.I - (t.ofLp ⬝ᵥ K *ᵥ t.ofLp : ℝ) / 2)

/-- All characteristic-function limits in the displayed identification, with the
archived expectation computed directly on the original sample space. -/
theorem gaussian_source_characteristic_limits
    (X : ℕ → Ω → V d) (Y : Ω → V d) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (m : ℕ → V d) (K : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG : ∀ n, GaussianCharacteristicParameters (P.map (X n)) (m n) (K n))
    (hY2 : MemLp Y 2 P) (hconv : Tendsto (fun n => eLpNorm (X n - Y) 2 P) atTop (𝓝 0)) :
    let μ := sourceGvecMean P Y
    let C := sourceGvecCov P Y
    Tendsto m atTop (𝓝 μ) ∧ Tendsto K atTop (𝓝 C) ∧
    (∀ t : V d,
      (∀ n, charFun (P.map (X n)) t =
        ∫ ω, Complex.exp (inner ℝ t (X n ω) * Complex.I) ∂P) ∧
      (∀ n, charFun (P.map (X n)) t = gaussianParameterCharacteristic t (m n) (K n)) ∧
      Tendsto (fun n => charFun (P.map (X n)) t) atTop (𝓝 (charFun (P.map Y) t)) ∧
      Tendsto (fun n => gaussianParameterCharacteristic t (m n) (K n)) atTop (𝓝 (gaussianParameterCharacteristic t μ C)) ∧
      charFun (P.map Y) t = gaussianParameterCharacteristic t μ C ∧
      gaussianParameterCharacteristic t μ C = charFun (multivariateGaussian μ C) t) ∧
    P.map Y = multivariateGaussian μ C := by
  dsimp only
  obtain ⟨hm, hK, hLaw, -⟩ :=
    gvec_full_source_named_parameters P X Y hX hY m K hG hY2 hconv
  have hGX (n : ℕ) : HasGaussianLaw (X n) P :=
    ⟨(hX n).aemeasurable, gaussianScalarTests_isGaussian
      (gaussianAffineIid_scalarTests (gaussianCharacteristic_affineIid (hG n)))⟩
  have hGY := gvec_hasGaussianLaw_limit X Y hX hY hGX hY2 hconv
  have hpar := (gvec_gaussian_actual_law Y hY hGY).1
  have hprob := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv
  have hdist := hprob.tendstoInDistribution (fun n => (hX n).aemeasurable)
  refine ⟨hm, hK, fun t => ?_, hLaw⟩
  have hφ := hdist.tendsto_charFun t
  refine ⟨fun n => ?_, fun n => (hG n).2 t, hφ, ?_, hpar.2 t, ?_⟩
  · rw [charFun_apply, integral_map (hX n).aemeasurable (by fun_prop)]
    simp only [real_inner_comm t]
  · simpa only [(hG _).2 t, hpar.2 t, gaussianParameterCharacteristic] using hφ
  · rw [← hLaw]
    exact (hpar.2 t).symm

/-- For every finite p ≥ 1 the p-th norm powers are uniformly bounded in L² and
uniformly integrable, and the original vectors converge in probability and in Lᵖ. -/
theorem gaussian_source_power_bound_and_convergence
    (X : ℕ → Ω → V d) (Y : Ω → V d) (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hG : ∀ n, HasGaussianLaw (X n) P)
    (hY2 : MemLp Y 2 P) (hconv : Tendsto (fun n => eLpNorm (X n - Y) 2 P) atTop (𝓝 0))
    (p : ℝ) (hp : 1 ≤ p) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      eLpNorm (fun ω => ‖X n ω‖ ^ p) 2 P ≤ C) ∧
    ProSto.Basics.IsUniformlyIntegrable P (fun n ω => ‖X n ω‖₊ ^ p) ∧
    TendstoInMeasure P X atTop Y ∧
    MemLp Y (ENNReal.ofReal p) P ∧
    Tendsto (fun n => eLpNorm (X n - Y) (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  have hpos := zero_lt_one.trans_le hp
  have hexp : 1 ≤ (2 : ℝ≥0∞) * ENNReal.ofReal p := by
    have one_le : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
    calc
      1 ≤ 1 * ENNReal.ofReal p := by simpa using one_le
      _ ≤ 2 * ENNReal.ofReal p := by gcongr; norm_num
  obtain ⟨B, hB, hb⟩ := gvec_uniform_Lp_bound X Y hX hG hY2 hconv _ hexp (by finiteness)
  refine ⟨⟨B ^ p, ENNReal.rpow_lt_top_of_nonneg hpos.le hB.ne, fun n => ?_⟩,
    gvec_norm_powers_UI X Y hX hG hY2 hconv p hp,
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv,
    gvec_Lp_convergence X Y hX hY hG hY2 hconv p hp⟩
  rw [eLpNorm_norm_rpow _ (hX n).aestronglyMeasurable hpos]
  exact ENNReal.rpow_le_rpow (hb n) hpos.le

end ProSto.Brownian
