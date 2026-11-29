import ProSto.Brownian.LLIArbitraryInitialValue
import ProSto.Brownian.BrownianIndependentUnitBlocks

/-! Centering, sign symmetry and time inversion in the one-sided proof of the LIL. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section

namespace ProSto.Brownian

/-- Inversion exchanges the two normalized path limits on each individual sample. -/
theorem source_lil_inversion_path_limits {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    let small := fun t : ℝ≥0 => ((timeInvertedPath B t ω / lliSmallTimeScale t : ℝ) : EReal)
    let large := fun t : ℝ≥0 => ((B t ω / lliLargeTimeScale t : ℝ) : EReal)
    liminf small (𝓝[>] 0) = liminf large atTop ∧
      limsup small (𝓝[>] 0) = limsup large atTop := by
  dsimp only
  have he : (fun t : ℝ≥0 => ((timeInvertedPath B t ω / lliSmallTimeScale t : ℝ) : EReal))
      =ᶠ[𝓝[>] 0] (fun t : ℝ≥0 => ((B t ω / lliLargeTimeScale t : ℝ) : EReal)) ∘ Inv.inv := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, lli_ratio_time_inversion B t ht ω]
  have hmap : map (Inv.inv : ℝ≥0 → ℝ≥0) (𝓝[>] 0) = atTop := inv_nhdsGT_zero
  rw [Filter.liminf_congr he,Filter.limsup_congr he,Filter.liminf_comp,Filter.limsup_comp,
    hmap]
  exact ⟨rfl,rfl⟩

/-- The centered process on the original space, its negative and its time
inverse have identical path laws in the cylinder sigma algebra. -/
theorem source_lil_reduced_path_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    let C := fun t ω => B t ω - B 0 ω
    IsBrownianReal C P ∧ (∀ ω, C 0 ω = 0) ∧
      P.map (fun ω t => C t ω) = P.map (fun ω t => -C t ω) ∧
      P.map (fun ω t => C t ω) = P.map (fun ω t => timeInvertedPath C t ω) := by
  let C := fun t ω => B t ω - B 0 ω
  have hC : IsBrownianReal C P := lli_center_isBrownian hi hl hc
  have hmC (t) : Measurable (C t) := (hm t).sub (hm 0)
  refine ⟨hC,fun _ => sub_self _,?_,?_⟩
  · exact brownian_preBrownian_path_law_eq P C _ hC.toIsPreBrownianReal
      hC.neg.toIsPreBrownianReal hmC (fun t => (hmC t).neg)
  · exact brownian_preBrownian_path_law_eq P C _ hC.toIsPreBrownianReal
      (timeInverted_isBrownianReal hC).toIsPreBrownianReal hmC
      (fun t => (hmC t⁻¹).const_mul (t : ℝ))

/-- For this probability space, the one-sided small-time result for zero-start
Brownian processes suffices to prove the four source limits for an arbitrary
initial value. -/
theorem source_lil_of_one_sided_small_time {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (oneSided : ∀ (D : ℝ≥0 → Ω → ℝ), IsBrownianReal D P → (∀ t, Measurable (D t)) →
      ∀ᵐ ω ∂P, limsup (fun t => ((D t ω / lliSmallTimeScale t : ℝ) : EReal))
        (𝓝[>] 0) = 1)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t-s)) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∀ᵐ ω ∂P,
      liminf (fun t => (((B t ω - B 0 ω)/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = -1 ∧
      limsup (fun t => (((B t ω - B 0 ω)/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = 1 ∧
      liminf (fun t => ((B t ω/lliLargeTimeScale t : ℝ) : EReal)) atTop = -1 ∧
      limsup (fun t => ((B t ω/lliLargeTimeScale t : ℝ) : EReal)) atTop = 1 := by
  have both (D : ℝ≥0 → Ω → ℝ) (hD : IsBrownianReal D P) (hmD : ∀ t, Measurable (D t)) :
      ∀ᵐ ω ∂P, liminf (fun t => ((D t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = -1 ∧
        limsup (fun t => ((D t ω/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = 1 := by
    filter_upwards [oneSided D hD hmD,oneSided _ hD.neg (fun t => (hmD t).neg)] with ω hu hn
    have he : (fun t => (((-D t ω)/lliSmallTimeScale t : ℝ) : EReal)) =
        -(fun t => ((D t ω/lliSmallTimeScale t : ℝ) : EReal)) := by
      funext t
      simp only [Pi.neg_apply,neg_div,EReal.coe_neg]
    change limsup (fun t => (((-D t ω)/lliSmallTimeScale t : ℝ) : EReal)) (𝓝[>] 0) = 1 at hn
    rw [he,EReal.limsup_neg] at hn
    exact ⟨by simpa only [neg_neg] using congrArg Neg.neg hn,hu⟩
  let C := fun t ω => B t ω - B 0 ω
  have hC : IsBrownianReal C P := lli_center_isBrownian hi hl hc
  have hmC (t) : Measurable (C t) := (hm t).sub (hm 0)
  filter_upwards [both C hC hmC,both (timeInvertedPath C) (timeInverted_isBrownianReal hC)
    (fun t => (hmC t⁻¹).const_mul (t : ℝ))] with ω hs hI
  obtain ⟨hinf,hsup⟩ := source_lil_inversion_path_limits C ω
  obtain ⟨hlow,hup⟩ := lli_lim_bounds_add_vanishing atTop (fun t => C t ω / lliLargeTimeScale t)
    (fun t => B 0 ω / lliLargeTimeScale t) (-1) 1 (hinf.symm.trans hI.1)
    (hsup.symm.trans hI.2) (lli_large_time_scale_tendsto.const_div_atTop _)
  have he (t) : C t ω / lliLargeTimeScale t + B 0 ω / lliLargeTimeScale t =
      B t ω / lliLargeTimeScale t := by rw [← add_div]; simp [C]
  exact ⟨hs.1,hs.2,by simpa only [he,EReal.coe_neg,EReal.coe_one] using hlow,by simpa only [he,EReal.coe_one] using hup⟩

end ProSto.Brownian
