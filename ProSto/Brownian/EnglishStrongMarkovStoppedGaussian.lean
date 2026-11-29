import ProSto.Brownian.BmStrongMarkovAECompanion
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.VectorTimeInversionSourceCovariance

/-! The stopped process has the original finite-dimensional Gaussian laws
and the same coordinate covariance, conditional on a finite stop. -/
open MeasureTheory ProbabilityTheory Set ProSto.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_stopped_shift_gaussian_covariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hpos : 0 < P {ω | T ω < ∞}) :
    let Q := cond P {ω | T ω < ∞}
    let Y := sourceBrownianStoppedShift B T
    (∀ {m : ℕ} (u : Fin m → ℝ≥0), Q.map (fun ω i => Y ω (u i)) =
      P.map (fun ω i => B (u i) ω)) ∧
    IsGaussianProcess (fun t ω => Y ω t) Q ∧
    (∀ i j : Fin d, ∀ s t : ℝ≥0, covariance (fun ω => Y ω s i) (fun ω => Y ω t j) Q =
      covariance (fun ω => B s ω i) (fun ω => B t ω j) P) ∧
    (∀ i j : Fin d, ∀ s t : ℝ≥0, covariance (fun ω => Y ω s i) (fun ω => Y ω t j) Q =
      if i=j then min (s:ℝ) t else 0) := by
  let Q := cond P {ω | T ω < ∞}
  let Y := sourceBrownianStoppedShift B T
  let L := fun ω t => B t ω
  have hL : Measurable L := Measurable.of_eval fun t => (hB.adapted t).mono (F.le t) le_rfl
  have hY : HasLaw Y (P.map L) Q := (bm_strong_markov_ae_companion d P F B hB T hT hpos).2.2.2.1
  have law {ι : Type} (u : ι → ℝ≥0) : Q.map (fun ω i => Y ω (u i)) = P.map (fun ω i => B (u i) ω) := by
    let E := fun p : ℝ≥0 → Fin d → ℝ => fun i => p (u i)
    have hE : Measurable E := Measurable.of_eval fun i => measurable_pi_apply _
    calc
      _ = (Q.map Y).map E := (hE.aemeasurable.map_map_of_aemeasurable hY.aemeasurable).symm
      _ = (P.map L).map E := congrArg (Measure.map E) hY.map_eq
      _ = _ := hE.aemeasurable.map_map_of_aemeasurable hL.aemeasurable
  have hc (i j : Fin d) (s t : ℝ≥0) :
      covariance (fun ω => Y ω s i) (fun ω => Y ω t j) Q =
      covariance (fun ω => B s ω i) (fun ω => B t ω j) P := by
    have hm (r : ℝ≥0) (k : Fin d) : Measurable (fun p : ℝ≥0 → Fin d → ℝ => p r k) :=
      (measurable_pi_apply k).comp (measurable_pi_apply r)
    exact (hY.covariance_fun_comp (hm s i).aemeasurable (hm t j).aemeasurable).trans
      (((hasLaw_map (P := P) hL.aemeasurable).covariance_fun_comp (hm s i).aemeasurable (hm t j).aemeasurable).symm)
  refine ⟨fun u => law u,⟨fun I => ?_⟩,hc,fun i j s t =>
    (hc i j s t).trans (hB.isEnglishSourceBrownian.zeroStart_coordinate_covariance hB.zero_ae i j s t)⟩
  let E := fun p : ℝ≥0 → Fin d → ℝ => I.restrict p
  have hm : Measurable E := Measurable.of_eval fun i => measurable_pi_apply _
  refine ⟨hm.comp_aemeasurable hY.aemeasurable,?_⟩
  change IsGaussian (Q.map (fun ω (i : I) => Y ω i))
  rw [law (fun (i : I) => (i:ℝ≥0))]
  exact ((hB.isEnglishSourceBrownian.zeroStart_isGaussianProcess hB.zero_ae).hasGaussianLaw I).isGaussian_map

end ProSto.Brownian
