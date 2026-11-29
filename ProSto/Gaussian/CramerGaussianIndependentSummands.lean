import ProSto.Gaussian.CramerGaussianLawIdentification

/-!
Cramér's independent-summand decomposition on the original probability space.
Only AE measurability, actual independence and Gaussianity of the sum are
assumed. Exponential moments, nonvanishing, the entire logarithm and its
quadratic form are derived in the imported proof stages. Degenerate Gaussians
are included. This supplies a prerequisite for the Darmois–Skitovich source
statement in `ch-gaussiennes.tex:393–399`; it is not the full latter theorem.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X Y : Ω → ℝ}

theorem cramerGaussian_independent_left_summand
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) : HasGaussianLaw X P := by
  obtain ⟨g, hg, hg0, hgf⟩ :=
    (cramerGaussian_summands_entire_logarithms hX hY hXY hS).1
  have hbound (z : ℂ) : (g z).re ≤ (∫ ω, X ω ∂P) * z.re +
      ((Var[fun ω ↦ X ω + Y ω; P]).toNNReal / 2 : ℝ) * z.re ^ 2 := by
    simpa only [div_mul_eq_mul_div] using
      cramerGaussian_left_logarithm_re_bound hX hY hXY hS hgf z
  have hquad := cramerGaussian_logarithm_is_quadratic hg hg0 (by positivity) hbound
  apply cramerGaussian_complexMGF_quadratic_identification hX
    (cramerGaussian_summands_memLp hX hY hXY hS 2).1
    (cramerGaussian_integrableExpSet hX hY hXY hS).1
  intro z
  rw [← hgf z, hquad z]

theorem cramerGaussian_independent_summands
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hS : HasGaussianLaw (fun ω ↦ X ω + Y ω) P) :
    HasGaussianLaw X P ∧ HasGaussianLaw Y P := by
  exact ⟨cramerGaussian_independent_left_summand hX hY hXY hS,
    cramerGaussian_independent_left_summand hY hX hXY.symm
      (by simpa only [add_comm] using hS)⟩

end ProSto.Gaussian
