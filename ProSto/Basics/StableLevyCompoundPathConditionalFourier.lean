import ProSto.Basics.StableLevyCompoundPoissonPathModel
import ProSto.Basics.StableLevyCompoundFixedMarkBlocks
import ProSto.Basics.StableLevyCountableIndependentSelection
import ProSto.Poisson.PpsCharacterizationCountingIndependence

/-! The actual compound-Poisson path's joint conditional Fourier factors.
Conditioning is on the whole actual finite clock-count vector. The mark
law and all finite block independence are derived from the explicit
clock-times-iid-marks model; no moments or jump-law contract is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyCompoundPath_conditional_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (θ : Fin k → ℝ) :
    (stableLevyCompoundPathInput μ rate)[
      (fun ω => ∏ j : Fin k, Complex.exp ((((stableLevyCompoundPath ω (u j.succ)-
        stableLevyCompoundPath ω (u j.castSucc))*θ j : ℝ) : ℂ)*Complex.I)) |
      MeasurableSpace.comap (fun ω : StableLevyCompoundPathSample => fun i : Fin (k+1) => sourcePoissonCount ω.1.val (u i)) inferInstance] =ᵐ[stableLevyCompoundPathInput μ rate]
      (fun ω => ∏ j : Fin k, charFun μ (θ j)^
        (sourcePoissonCount ω.1.val (u j.succ)-sourcePoissonCount ω.1.val (u j.castSucc))) := by
  haveI := sourcePoissonGoodClockLaw_probability rate hr
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let C : StableLevyCompoundPathSample → (Fin (k+1) → ℕ) := fun ω i => sourcePoissonCount ω.1.val (u i)
  let G : (Fin (k+1) → ℕ) → (ℕ → ℝ) → ℂ := fun c z => ∏ j : Fin k,
    Complex.exp (((((∑ i ∈ Finset.range (c j.succ),z i)-(∑ i ∈ Finset.range (c j.castSucc),z i))*θ j : ℝ) : ℂ)*Complex.I)
  have hC : Measurable C := measurable_pi_iff.mpr (fun i => (measurable_sourcePoissonCount _).comp
    (measurable_subtype_coe.comp measurable_fst))
  have hG (c : Fin (k+1) → ℕ) : Measurable (G c) := by dsimp only [G];fun_prop
  have hGN (c : Fin (k+1) → ℕ) (z : ℕ → ℝ) : ‖G c z‖ ≤ 1 := by
    simp [G,Complex.norm_prod,Complex.norm_exp]
  have hCX : IndepFun C Prod.snd Q := indepFun_prod
    (measurable_pi_iff.mpr (fun i => (measurable_sourcePoissonCount _).comp measurable_subtype_coe)) measurable_id
  have hh := stableLevy_countable_independent_selection_condExp Q C hC Prod.snd measurable_snd hCX G hG 1 hGN
  have hM : Q.map Prod.snd = stableLevyOriginalIidLaw μ :=
    (measurePreserving_snd : MeasurePreserving Prod.snd Q (stableLevyOriginalIidLaw μ)).map_eq
  rw [hM] at hh
  have hfixed (c : Fin (k+1) → ℕ) (hc : Monotone c) :
      (∫ z, G c z ∂stableLevyOriginalIidLaw μ) = ∏ j : Fin k, charFun μ (θ j)^(c j.succ-c j.castSucc) := by
    have hraw := stableLevy_iid_fixed_mark_blocks_fourier (stableLevyOriginalIidLaw μ)
      stableLevyOriginalCoordinate stableLevyOriginalCoordinate_measurable μ
      (stableLevyOriginalCoordinate_independent μ) (stableLevyOriginalCoordinate_hasLaw μ) c hc θ
    have he : G c = fun z : ℕ → ℝ => ∏ j : Fin k,
        Complex.exp ((((∑ i ∈ Finset.Ico (c j.castSucc) (c j.succ),z i)*θ j : ℝ) : ℂ)*Complex.I) := by
      funext z
      dsimp only [G]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Finset.sum_Ico_eq_sub _ (hc (Fin.castSucc_le_succ j))]
    rw [he]
    exact hraw
  have hmono (ω : StableLevyCompoundPathSample) : Monotone (C ω) := by
    intro i j hij
    exact sourcePoissonCount_mono ω.1.val (u i) (u j) (u i).property (hu hij) ω.1.property.1 ω.1.property.2
  change Q[(fun ω => G (C ω) ω.2) | MeasurableSpace.comap C inferInstance] =ᵐ[Q]
    (fun ω => ∏ j : Fin k, charFun μ (θ j)^(C ω j.succ-C ω j.castSucc))
  exact hh.trans (Eventually.of_forall (fun ω => hfixed (C ω) (hmono ω)))

end ProSto.Basics
