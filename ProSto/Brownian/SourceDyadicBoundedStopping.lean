import ProSto.Brownian.BmhitActualStoppedExponential
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The upper-dyadic approximation used in the bounded optional-stopping
argument of the French Brownian chapter, lines 798–801. -/

open MeasureTheory ProbabilityTheory Filter ProSto.Poisson
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The observed grid index is itself a discrete-time stopping time. The
sampled martingale at that index has the original mean and converges in L¹
to its value at the genuine bounded stopping time. -/
theorem bounded_stopping_dyadic_indices {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (R : ℝ≥0) (hb : ∀ ω, T ω ≤ R) :
    let ix := fun (n : ℕ) ω => Nat.floor ((T ω).toNNReal * (2 : ℝ≥0) ^ n) + 1
    let D := fun (n : ℕ) ω => poissonDyadicTime n (ix n ω)
    (∀ n k : ℕ, MeasurableSet[F (poissonDyadicTime n k)] {ω | ix n ω ≤ k}) ∧
    (∀ ω, Tendsto (fun n => D n ω) atTop (𝓝 (T ω).toNNReal)) ∧
    (∀ n, (∫ ω, M (D n ω) ω ∂P) = ∫ ω, M 0 ω ∂P) ∧
    Tendsto (fun n => eLpNorm (fun ω => M (D n ω) ω - M (T ω).toNNReal ω) 1 P)
      atTop (𝓝 0) ∧
    (∫ ω, M (T ω).toNNReal ω ∂P) = ∫ ω, M 0 ω ∂P := by
  let ix := fun (n : ℕ) ω => Nat.floor ((T ω).toNNReal * (2 : ℝ≥0) ^ n) + 1
  let D := fun (n : ℕ) ω => poissonDyadicTime n (ix n ω)
  have he (n : ℕ) (ω : Ω) : poissonStoppingDyadic T n ω = (D n ω : ℝ≥0∞) := by
    simp [poissonStoppingDyadic, boundedStopping_dyadic_ne_top T R hb ω, D, ix,
      poissonDyadicTime, poissonDyadicUpper]
  have hlim (ω : Ω) : Tendsto (fun n => D n ω) atTop (𝓝 (T ω).toNNReal) :=
    poissonDyadicUpper_tendsto _
  have hUI := continuousBoundedStopping_dyadic_uniformIntegrable P F M hM T hT R hb
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun n => M (D n ω) ω) atTop (𝓝 (M (T ω).toNNReal ω)) :=
    hc.mono fun ω hω => hω.continuousAt.tendsto.comp (hlim ω)
  have hz := hUI.memLp_of_ae_tendsto hAE
  refine ⟨?_, hlim, ?_, tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
    hUI.aestronglyMeasurable hz hUI.unifIntegrable hAE,
    (continuousBoundedStopping_integral P F M hM hc T hT R hb).2⟩
  · intro n k
    have hh := poissonStoppingDyadic_isStoppingTime F T hT n (poissonDyadicTime n k)
    change MeasurableSet[F (poissonDyadicTime n k)]
      {ω | poissonStoppingDyadic T n ω ≤ (poissonDyadicTime n k : ℝ≥0∞)} at hh
    simpa only [he, ENNReal.coe_le_coe, D, poissonDyadicTime,
      div_le_div_iff_of_pos_right (by positivity : (0 : ℝ≥0) < 2 ^ n), Nat.cast_le] using hh
  · intro n
    change (∫ ω, M (poissonDyadicUpper n (T ω).toNNReal) ω ∂P) = ∫ ω, M 0 ω ∂P
    rw [integral_congr_ae (continuousBoundedStopping_dyadic_condExp P F M hM T hT R hb n),
      integral_condExp (poissonStoppingDyadic_isStoppingTime F T hT n).measurableSpace_le]
    symm
    simpa using hM.setIntegral_eq (i := 0) (j := R+1) zero_le MeasurableSet.univ

/-- For the cap of the actual level-hit time of a French Brownian motion, the
dyadic optional-stopping argument applies to its actual exponential martingale
for every real horizon. -/
theorem IsFrenchSourceBrownian.capped_hit_dyadic_optional_stopping
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a c : ℝ) (R : ℝ≥0) :
    let X := fun t ω => B t ω 0
    let T := fun ω => min (brownianLevelHittingTime X a ω) (R : ℝ≥0∞)
    let D := fun n ω => poissonDyadicUpper n (T ω).toNNReal
    let M := fun (t : ℝ≥0) ω => Real.exp (c * X t ω - c ^ 2 * (t : ℝ) / 2)
    (∀ n, (∫ ω, M (D n ω) ω ∂P) = 1) ∧
      Tendsto (fun n => eLpNorm (fun ω => M (D n ω) ω - M (T ω).toNNReal ω) 1 P)
        atTop (𝓝 0) ∧ (∫ ω, M (T ω).toNNReal ω ∂P) = 1 := by
  let X := fun t ω => B t ω 0
  let T := fun ω => min (brownianLevelHittingTime X a ω) (R : ℝ≥0∞)
  let M := fun (t : ℝ≥0) ω => Real.exp (c * X t ω - c ^ 2 * (t : ℝ) / 2)
  have hX : IsBrownianReal X P := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  let H := scalarBrownianNaturalFiltration X hm
  let G := brownianNullAugmentedFiltration P H
  let : P.IsComplete := hF.ambient_isComplete
  have hadapt (t : ℝ≥0) : Measurable[G t] (X t) :=
    (bmprop_natural_adapted X hm t).mono (brownianNullAugmentedFiltration_base_le P H t) le_rfl
  have hT : IsStoppingTime G T :=
    (brownianLevelHittingTime_isStoppingTime P G (brownianNullAugmentedFiltration_complete P H)
      X hadapt hX.cont a).min (isStoppingTime_const G R)
  have hM : Martingale M G P := brownianNullAugmentedFiltration_martingale P H M
    (scalarBrownian_exponential_martingale hX hm c)
  have hcont : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [hX.cont] with ω hω
    dsimp [M]
    fun_prop
  have hM0 : (∫ ω, M 0 ω ∂P) = 1 := by
    have he : M 0 =ᵐ[P] fun _ => 1 := by
      filter_upwards [h0] with ω hω
      simp [M, X, hω]
    simp [integral_congr_ae he]
  obtain ⟨_, _, hd, hL, hs⟩ := bounded_stopping_dyadic_indices P G M hM hcont T hT R
    (fun _ => min_le_right _ _)
  exact ⟨fun n => (hd n).trans hM0, hL, hs.trans hM0⟩

end ProSto.Brownian
