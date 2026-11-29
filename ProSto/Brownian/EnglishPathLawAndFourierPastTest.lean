import ProSto.Brownian.EnglishFilteredFourierLaplaceClauses
import Mathlib.Probability.Independence.Integration

/-! Brownian motion as a property of the law of continuous paths, and the
archived oscillatory-past test in the English Fourier proof. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

private theorem englishBrownian_of_same_path_law {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {P : Measure Ω} {Q : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → C(ℝ≥0,Fin d → ℝ)) (Y : Ξ → C(ℝ≥0,Fin d → ℝ))
    (hmY : Measurable Y) (hxy : IdentDistrib X Y P Q)
    (hX : IsEnglishSourceBrownian d P (fun t ω => X ω t)) :
    IsEnglishSourceBrownian d Q (fun t ω => Y ω t) := by
  have inc (s t : ℝ≥0) (hst : s ≤ t) : HasLaw (fun ω => Y ω t-Y ω s) (sourceBrownianGaussian d (t-s)) Q := by
    have h := hxy.comp ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s))
    exact ⟨h.aemeasurable_snd,h.map_eq.symm.trans (hX.increment_law s t hst).map_eq⟩
  refine ⟨fun t => (ContinuousMap.measurable_eval t).comp hmY,ae_of_all _ (fun ω => (Y ω).continuous),?_,inc⟩
  intro n u hu hs
  let g := fun (z : C(ℝ≥0,Fin d → ℝ)) (i : Fin n) => z (u i.succ)-z (u i.castSucc)
  have hg : Measurable g := Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hd := hxy.comp hg
  have hn (i : Fin n) := hs.monotone (Fin.castSucc_le_succ i)
  apply (iIndepFun_iff_hasLaw_pi_pi (fun i => inc _ _ (hn i))).mpr
  exact ⟨hd.aemeasurable_snd,hd.map_eq.symm.trans
    ((hX.independent n u hu hs).hasLaw_pi (fun i => hX.increment_law _ _ (hn i))).map_eq⟩

theorem englishBrownian_iff_of_continuous_path_law {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {d : ℕ} {P : Measure Ω} {Q : Measure Ξ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : Ω → C(ℝ≥0,Fin d → ℝ)) (Y : Ξ → C(ℝ≥0,Fin d → ℝ))
    (hmX : Measurable X) (hmY : Measurable Y) (hlaw : IdentDistrib X Y P Q) :
    IsEnglishSourceBrownian d P (fun t ω => X ω t) ↔ IsEnglishSourceBrownian d Q (fun t ω => Y ω t) :=
  ⟨englishBrownian_of_same_path_law X Y hmY hlaw, englishBrownian_of_same_path_law Y X hmX hlaw.symm⟩

theorem conditional_fourier_oscillatory_past_test
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (D : Ω → Fin d → ℝ) (hD : Measurable[mΩ] D)
    (v : ℝ≥0) (hc : ∀ u, P[(fun ω => Complex.exp ((sourceBrownianDot u (D ω):ℂ)*Complex.I)) | m] =ᵐ[P]
        fun _ => Complex.exp (-(((v:ℝ)*sourceBrownianFrequencySquare u/2:ℝ):ℂ)))
    (Z : Ω → ℝ) (hZ : Measurable[m] Z) (a : ℝ) (u : Fin d → ℝ) :
    ∫ ω, Complex.exp ((a*Z ω:ℝ)*Complex.I)*Complex.exp ((sourceBrownianDot u (D ω):ℂ)*Complex.I) ∂P =
    (∫ ω, Complex.exp ((a*Z ω:ℝ)*Complex.I) ∂P)*Complex.exp (-(((v:ℝ)*sourceBrownianFrequencySquare u/2:ℝ):ℂ)) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hl,hi⟩ := (gaussian_increment_independent_iff_conditional_fourier P m hm D hD v).mpr hc
  let Z' := fun ω => Complex.exp ((a*Z ω:ℝ)*Complex.I)
  let g := fun x : Fin d → ℝ => Complex.exp ((sourceBrownianDot u x:ℂ)*Complex.I)
  have hz : Measurable[m] Z' := by dsimp [Z'];fun_prop
  have hg : Measurable g := by dsimp [g,sourceBrownianDot];fun_prop
  have hind : IndepFun Z' (g ∘ D) P := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left hi.symm hz.comap_le)
      (hg.comp (comap_measurable D)).comap_le)
  have hmul := hind.integral_fun_mul_eq_mul_integral (hz.mono hm le_rfl).aestronglyMeasurable
    (hg.comp hD).aestronglyMeasurable
  change (∫ ω, Z' ω*g (D ω) ∂P) = (∫ ω, Z' ω ∂P)*_
  rw [show (∫ ω, Z' ω*g (D ω) ∂P) = (∫ ω, Z' ω ∂P)*(∫ ω, g (D ω) ∂P) from hmul]
  congr 1
  exact (hl.integral_comp (f:=g) hg.aestronglyMeasurable).trans (sourceBrownianGaussian_fourier_integral u v)

end ProSto.Brownian
