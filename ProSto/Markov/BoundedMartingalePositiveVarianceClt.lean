import ProSto.Markov.BoundedMartingaleCltLindeberg
import ProSto.Markov.SourceDistributionLawTransport

/-! The accepted principal martingale CLT, applied only in its positive
variance regime, and the actual Gaussian scaling/symmetry law. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω : Type*} [MeasurableSpace Ω]

theorem boundedMartingale_positiveVariance_clt (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ n,MemLp (M n) 2 P) (B : ℝ) (hB : ∀ k ω,|M (k+1) ω-M k ω|≤B)
    (v : ℝ) (hv : 0<v)
    (hV : ∀ᵐ ω ∂P,Tendsto (fun n => ProSto.Martingales.obliqueBracket ℱ P M n ω/(n : ℝ)) atTop (𝓝 v)) :
    TendstoInDistribution (fun n ω => -M n ω/Real.sqrt (n : ℝ)) atTop id (fun _ => P)
      (gaussianReal 0 (Real.toNNReal v)) := by
  have hstd := ProSto.Martingales.tlcmart_full_source_theorem P ℱ M hM hL2
    (boundedMartingaleCltScale v) (boundedMartingaleCltScale_pos v hv)
    (boundedMartingaleCltScale_tendsto v hv) (boundedMartingaleClt_normalized_bracket P ℱ M v hv hV)
    (boundedMartingaleClt_lindeberg P ℱ M B hB v hv)
  have hs := MeasureTheory.TendstoInDistribution.continuous_comp
    (g := fun x : ℝ => -Real.sqrt v*x) (by fun_prop) hstd
  have hmap : Measure.map (fun x : ℝ => -Real.sqrt v*x) (gaussianReal 0 1)=gaussianReal 0 (Real.toNNReal v) := by
    rw [gaussianReal_map_const_mul]
    have hvar : (⟨(-Real.sqrt v)^2,sq_nonneg _⟩ : NNReal)=Real.toNNReal v := by
      apply Subtype.ext
      change (-Real.sqrt v)^2=(Real.toNNReal v : ℝ)
      rw [neg_sq,Real.sq_sqrt hv.le,Real.coe_toNNReal v hv.le]
    simp only [mul_zero,mul_one]
    exact congrArg (gaussianReal 0) hvar
  have ht : TendstoInDistribution (fun n ω => -Real.sqrt v*(M n ω/boundedMartingaleCltScale v n))
      atTop id (fun _ => P) (gaussianReal 0 (Real.toNNReal v)) := by
    apply sourceDistribution_retarget_law P (gaussianReal 0 1) (gaussianReal 0 (Real.toNNReal v)) _
      (fun x => -Real.sqrt v*x) id hs measurable_id.aemeasurable
    simpa only [Measure.map_id] using hmap
  apply sourceDistribution_eventually_ae_eq P _ _ _ id ht
  · intro n
    exact ((((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable.neg).div_const _).aemeasurable
  · filter_upwards [eventually_ge_atTop 1] with n hn
    filter_upwards [] with ω
    rw [boundedMartingaleCltScale,ite_eq_right (by omega : n≠0)]
    have hsn : Real.sqrt (n : ℝ)≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega))).ne'
    have hsv : Real.sqrt v≠0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp

end ProSto.Markov
