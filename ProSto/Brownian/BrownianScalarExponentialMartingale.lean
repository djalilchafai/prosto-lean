import ProSto.Brownian.BmFourierLaplaceMartingaleForward
import ProSto.Brownian.BmpropFullSourceTheorem

/-! The scalar-to-Fin1 bridge into the accepted vector exponential theorem.
No exponential-martingale hypothesis is imposed on the scalar Brownian process. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev scalarBrownianNaturalFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) :=
  Filtration.natural B (fun t => (hm t).stronglyMeasurable)

lemma scalarBrownian_finOne_filtered {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    IsSourceFilteredBrownianFromStart 1 P (scalarBrownianNaturalFiltration B hm)
      (fun t ω (_ : Fin 1) => B t ω) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hh := bmprop_natural_adapted B hm t
    let : MeasurableSpace Ω := scalarBrownianNaturalFiltration B hm t
    exact Measurable.of_eval (fun _ => hh)
  · filter_upwards [hB.cont] with ω hω
    exact continuous_pi (fun _ => hω)
  · intro s t hst
    have hL := hB.toIsPreBrownianReal.hasLaw_sub t s
    have hdist : nndist (t : ℝ) (s : ℝ) = t-s := by
      apply NNReal.eq
      simp only [coe_nndist, Real.dist_eq]
      rw [abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst.le)),
        NNReal.coe_sub hst.le]
    have hL' : HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t-s)) P := by
      convert hL using 1
      congr 1
      exact hdist.symm
    have hPi := (measurePreserving_piUnique (fun _ : Fin 1 => gaussianReal 0 (t-s))).symm.hasLaw
    have hh := hPi.comp hL'
    convert hh using 1
    · ext ω i
      rfl
    · rfl
  · intro s t hst
    have hi := hB.toIsPreBrownianReal.indepFun_shift s
    let e : (ℝ≥0 → ℝ) → Fin 1 → ℝ := fun f _ => f (t-s)
    have he : Measurable e := Measurable.of_eval (fun _ => measurable_pi_apply _)
    have hh := hi.comp he measurable_id
    have ht : s + (t-s) = t := add_tsub_cancel_of_le hst.le
    change Indep _ ((Filtration.natural B _) s) P
    rw [Filtration.natural_eq_comap]
    convert (IndepFun_iff_Indep _ _ _).mp hh using 1 <;>
      simp only [e, Function.comp_def, id_eq, ht]
    rfl

/-- The actual scalar exponential martingale, including every real frequency. -/
theorem scalarBrownian_exponential_martingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (c : ℝ) :
    Martingale (fun t ω => Real.exp (c * B t ω - c^2 * (t : ℝ) / 2))
      (scalarBrownianNaturalFiltration B hm) P := by
  have hz : ∀ᵐ ω ∂P, (fun _ : Fin 1 => B 0 ω) = 0 := by
    filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω
  have hh := sourceBrownian_laplace_exponential_martingale
    (scalarBrownian_finOne_filtered hB hm) hz (fun _ => c)
  convert hh using 1
  ext t ω
  simp [sourceBrownianLaplaceExponential, sourceBrownianDot,
    sourceBrownianFrequencySquare, pow_two]
end ProSto.Brownian
