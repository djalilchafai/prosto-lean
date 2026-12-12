import ProSto.Brownian.EnglishBrownianConditionalHeatSourceResolution
import ProSto.Gaussian.HeatBorelPrintedSourceTheorem

/-! French141–165: an explicit coherent conditional-heat version on the
original probability space, for every bounded Borel test. Fixed-time AE
conditional identities are kept distinct from pointwise differentiability
of the chosen Gaussian-kernel version. No arbitrary choice of conditional
versions is asserted to have time-regular paths. -/
open MeasureTheory ProbabilityTheory ProSto.Gaussian Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceBrownianCanonicalHeatValue (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  if 0<t then heatBorelPrintedConvolution d f t x else f x

def sourceBrownianCanonicalHeatLaplacian (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, deriv (deriv (fun r : ℝ =>
    sourceBrownianCanonicalHeatValue d f t (x+r•Pi.single i 1))) 0

def sourceBrownianCanonicalConditionalHeat {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (t : ℝ) (ω : Ω) : ℝ := sourceBrownianCanonicalHeatValue d f t (B 0 ω)

theorem sourceBrownianHeatConvolution_eq_printed (d : ℕ) (f : (Fin d → ℝ) → ℝ)
    (t : ℝ≥0) (x : Fin d → ℝ) :
    sourceBrownianHeatConvolution t f x = heatBorelPrintedConvolution d f t x := by
  apply integral_congr_ae
  filter_upwards with y
  unfold sourceWienerHeatKernel heatBorelPrintedKernel
  ring

theorem sourceBrownianCanonicalHeatValue_measurable (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (t : ℝ) :
    Measurable (sourceBrownianCanonicalHeatValue d f t) := by
  by_cases ht : 0<t
  · have hk : Measurable (heatBorelPrintedKernel d t) := by
      unfold heatBorelPrintedKernel
      fun_prop
    have hm : StronglyMeasurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        f p.2*heatBorelPrintedKernel d t (p.1-p.2)) :=
      ((hf.comp measurable_snd).mul (hk.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
    change Measurable (fun x => if 0 < t then heatBorelPrintedConvolution d f t x else f x)
    simpa only [ite_eq_left ht,heatBorelPrintedConvolution] using
      (hm.integral_prod_right' (ν := (volume : Measure (Fin d → ℝ)))).measurable
  · change Measurable (fun x => if 0 < t then heatBorelPrintedConvolution d f t x else f x)
    simpa only [ite_eq_right ht] using hf

theorem sourceBrownianCanonicalHeatLaplacian_eq_printed (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (t : ℝ) (ht : 0<t) (x : Fin d → ℝ) :
    sourceBrownianCanonicalHeatLaplacian d f t x = heatBorelPrintedLaplacian d f t x := by
  simp only [sourceBrownianCanonicalHeatLaplacian,sourceBrownianCanonicalHeatValue,
    ite_eq_left ht,heatBorelPrintedLaplacian]

theorem sourceBrownianCanonicalHeatValue_hasDerivAt (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ x, |f x|≤M)
    (t : ℝ) (ht : 0<t) (x : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => sourceBrownianCanonicalHeatValue d f s x)
      ((1/2:ℝ)*sourceBrownianCanonicalHeatLaplacian d f t x) t := by
  rw [sourceBrownianCanonicalHeatLaplacian_eq_printed d f t ht x]
  apply (heatBorelPrinted_heatEquation d f hf M hb t ht x).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp [sourceBrownianCanonicalHeatValue,hs]

theorem sourceBrownianCanonicalHeatValue_spatial_derivatives (d : ℕ)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ x, |f x|≤M)
    (t : ℝ) (ht : 0<t) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun r : ℝ => sourceBrownianCanonicalHeatValue d f t (x+r•Pi.single i 1))
      (∫ y, f y*heatBorelPrintedSpatialDerivative t (x-y) i) 0 ∧
    HasDerivAt (deriv (fun r : ℝ => sourceBrownianCanonicalHeatValue d f t (x+r•Pi.single i 1)))
      (∫ y, f y*heatBorelPrintedSpatialSecond t (x-y) i) 0 := by
  simpa only [sourceBrownianCanonicalHeatValue,ite_eq_left ht] using
    And.intro (heatBorelPrinted_hasDerivAt_coordinate d f hf M hb t ht x i)
      (heatBorelPrinted_second_hasDerivAt_coordinate d f hf M hb t ht x i)

theorem frenchBrownian_canonical_conditional_heat_version
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ x, |f x|≤M)
    (t : ℝ≥0) :
    P[(fun ω => f (B t ω)) | sourceBrownianInitialSigma B] =ᵐ[P]
      sourceBrownianCanonicalConditionalHeat B f t := by
  by_cases ht : 0<t
  · have htR : (0 : ℝ) < (t : ℝ) := ht
    have h := frenchBrownian_initial_conditional_convolution_companion hB t ht f hf M
      (by intro x; simpa only [Real.norm_eq_abs] using hb x)
    filter_upwards [h] with ω hω
    simpa only [sourceBrownianCanonicalConditionalHeat,sourceBrownianCanonicalHeatValue,
      ite_eq_left htR,sourceBrownianHeatConvolution_eq_printed d f t] using hω
  · have he : t=0 := le_antisymm (le_of_not_gt ht) bot_le
    subst t
    have hm : StronglyMeasurable[sourceBrownianInitialSigma B] (fun ω => f (B 0 ω)) :=
      (hf.comp (comap_measurable (B 0))).stronglyMeasurable
    have hi : Integrable (fun ω => f (B 0 ω)) P := by
      apply Integrable.mono' (integrable_const M)
      · exact (hf.comp (hB.measurable 0)).aestronglyMeasurable
      · exact Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hb (B 0 ω))
    rw [condExp_of_stronglyMeasurable (hB.measurable 0).comap_le hm hi]
    exact Eventually.of_forall (fun ω => by simp [sourceBrownianCanonicalConditionalHeat,
      sourceBrownianCanonicalHeatValue])

theorem frenchBrownian_canonical_conditional_heat_measurable
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (t : ℝ) :
    Measurable[sourceBrownianInitialSigma B] (sourceBrownianCanonicalConditionalHeat B f t) :=
  (sourceBrownianCanonicalHeatValue_measurable d f hf t).comp (comap_measurable (B 0))

theorem frenchBrownian_conditional_heat_full_source
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : IsFrenchSourceBrownian d P B)
    (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) (hb : ∃ M : ℝ, ∀ x, |f x|≤M) :
    (∀ t : ℝ≥0, P[(fun ω => f (B t ω)) | sourceBrownianInitialSigma B] =ᵐ[P]
      sourceBrownianCanonicalConditionalHeat B f t) ∧
    (∀ t : ℝ, Measurable[sourceBrownianInitialSigma B] (sourceBrownianCanonicalConditionalHeat B f t)) ∧
    (∀ ω, sourceBrownianCanonicalConditionalHeat B f 0 ω = f (B 0 ω)) ∧
    (∀ t : ℝ, 0<t → ∀ ω, HasDerivAt (fun s : ℝ => sourceBrownianCanonicalConditionalHeat B f s ω)
      ((1/2:ℝ)*sourceBrownianCanonicalHeatLaplacian d f t (B 0 ω)) t) ∧
    (∀ t : ℝ, 0<t → ∀ x : Fin d → ℝ, ∀ i : Fin d,
      HasDerivAt (fun r : ℝ => sourceBrownianCanonicalHeatValue d f t (x+r•Pi.single i 1))
        (∫ y, f y*heatBorelPrintedSpatialDerivative t (x-y) i) 0 ∧
      HasDerivAt (deriv (fun r : ℝ => sourceBrownianCanonicalHeatValue d f t (x+r•Pi.single i 1)))
        (∫ y, f y*heatBorelPrintedSpatialSecond t (x-y) i) 0) := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨fun t => frenchBrownian_canonical_conditional_heat_version hB f hf M hM t,
    fun t => frenchBrownian_canonical_conditional_heat_measurable B f hf t,?_,?_,?_⟩
  · intro ω
    simp [sourceBrownianCanonicalConditionalHeat,sourceBrownianCanonicalHeatValue]
  · intro t ht ω
    exact sourceBrownianCanonicalHeatValue_hasDerivAt d f hf M hM t ht (B 0 ω)
  · exact fun t ht x i => sourceBrownianCanonicalHeatValue_spatial_derivatives d f hf M hM t ht x i

end ProSto.Brownian
