import ProSto.Gaussian.SourceConditionalGaussianSchurLaw

/-! French lines 744–745. Translation to a centered pair transports the
entire conditional law on the original space. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- Undo the two translations in the centered conditional kernel. This step
uses disintegration and works for any measurable Euclidean pair. -/
theorem regression_condDistrib_translate {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y)
    (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)) :
    let Xc := fun ω => X ω - a
    let Yc := fun ω => Y ω - b
    ∀ᵐ x ∂P.map X, condDistrib Y X P x =
      ((condDistrib Yc Xc P) (x - a)).map (fun y => y + b) := by
  let Xc := fun ω => X ω - a
  let Yc := fun ω => Y ω - b
  let F := fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) => (z.1+a,z.2+b)
  have hF : Measurable F := by dsimp [F]; fun_prop
  let κ := condDistrib Yc Xc P
  let η := ((κ.map (fun y => y + b)).comap (fun x => x - a) (by fun_prop))
  have hη : ∀ x, η x = (κ (x - a)).map (fun y => y + b) :=
    fun x => Kernel.map_apply _ (by fun_prop) _
  have : IsMarkovKernel (κ.map (fun y => y+b)) := Kernel.IsMarkovKernel.map κ (by fun_prop)
  have hxc : Measurable Xc := hmX.sub_const _
  have hyc : Measurable Yc := hmY.sub_const _
  have hj : P.map (fun ω => (X ω,Y ω)) = (P.map Xc ⊗ₘ κ).map F := by
    rw [show P.map Xc ⊗ₘ κ = P.map (fun ω => (Xc ω,Yc ω)) from
      compProd_map_condDistrib hxc.aemeasurable hyc.aemeasurable, Measure.map_map hF (hxc.prodMk hyc)]
    simp only [Function.comp_def,F,Xc,Yc,sub_add_cancel]
  have he : condDistrib Y X P =ᵐ[P.map X] η := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hmX hmY
    rw [hj]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hF hs)) hxc,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hmX]
    apply lintegral_congr
    intro ω
    rw [hη,Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
    congr 1
    ext y
    simp [F,Xc]
  exact he.mono fun x hx => hx.trans (hη x)

private theorem centered_covariance_block {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hx : HasGaussianLaw X P) (hy : HasGaussianLaw Y P)
    (a : EuclideanSpace ℝ (Fin p)) (b : EuclideanSpace ℝ (Fin q)) :
    sourceGaussianCovarianceBlock P (fun ω => X ω - a) (fun ω => Y ω - b) =
      sourceGaussianCovarianceBlock P X Y := by
  ext i j
  change covariance (fun ω => X ω i - a i) (fun ω => Y ω j - b j) P = _
  have hi : Integrable (fun ω => X ω i) P := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).integrable_comp hx.integrable
  have hj : Integrable (fun ω => Y ω j) P := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).integrable_comp hy.integrable
  exact (covariance_sub_const_left hi (a i)).trans (covariance_sub_const_right hj (b j))

/-- Centering the original jointly Gaussian vectors gives a centered Gaussian
pair, preserves the conditioning sigma algebra, and the centered conditional
law recovers the original law by the inverse translations. -/
theorem source_gaussian_regression_centering {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y)
    (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P) :
    let mx := ∫ ω, X ω ∂P
    let my := ∫ ω, Y ω ∂P
    let Xc := fun ω => X ω - mx
    let Yc := fun ω => Y ω - my
    HasGaussianLaw (fun ω => (Xc ω,Yc ω)) P ∧
      (∫ ω, Xc ω ∂P) = 0 ∧ (∫ ω, Yc ω ∂P) = 0 ∧
      sourceGaussianCovarianceBlock P Xc Xc = sourceGaussianCovarianceBlock P X X ∧
      sourceGaussianCovarianceBlock P Xc Yc = sourceGaussianCovarianceBlock P X Y ∧
      sourceGaussianCovarianceBlock P Yc Yc = sourceGaussianCovarianceBlock P Y Y ∧
      MeasurableSpace.comap Xc inferInstance = MeasurableSpace.comap X inferInstance ∧
      ∀ᵐ x ∂P.map X, condDistrib Y X P x =
        ((condDistrib Yc Xc P) (x - mx)).map (fun y => y + my) := by
  dsimp only
  refine ⟨?_, ?_, ?_, centered_covariance_block P hg.fst hg.fst _ _,
    centered_covariance_block P hg.fst hg.snd _ _, centered_covariance_block P hg.snd hg.snd _ _,
    regression_comap_sub_const X _, regression_condDistrib_translate P X Y hmX hmY _ _⟩
  · apply (affine_image_hasGaussianLaw hg (ContinuousLinearMap.id ℝ _)
      (-(∫ ω, X ω ∂P), -(∫ ω, Y ω ∂P))).congr
    exact Filter.Eventually.of_forall fun ω => Prod.ext (by dsimp; abel) (by dsimp; abel)
  · rw [integral_sub hg.fst.integrable (integrable_const _), integral_const]; simp
  · rw [integral_sub hg.snd.integrable (integrable_const _), integral_const]; simp

end ProSto.Gaussian
