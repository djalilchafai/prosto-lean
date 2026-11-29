import ProSto.Brownian.EnglishBrownianInitialTransport
import ProSto.Brownian.EnglishBrownianInitialModels
import ProSto.Brownian.VectorTimeInversionSourceCovariance
import ProSto.Brownian.FrenchBrownianInitialProcessIndependence

/-! A French two-dimensional Brownian motion with identical standard-normal
initial coordinates independent of the noise. Distinct coordinates have
covariance one at every pair of times. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
noncomputable section
namespace ProSto.Brownian

theorem french_brownian_centered_independent_process_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hm : ∀ t,Measurable (B t)) :
    IsFrenchSourceBrownian d P B ↔ IsFrenchSourceBrownian d P (sourceCenteredProcess B) ∧
      (∀ ω,sourceCenteredProcess B 0 ω=0) ∧ IndepFun (B 0) (fun ω t => sourceCenteredProcess B t ω) P := by
  constructor
  · intro h
    exact ⟨h.toIsEnglishSourceBrownian.center_isFrench,fun _ => sub_self _,h.initial_independent_centered_process⟩
  · rintro ⟨h,hz,hi⟩
    apply (frenchBrownian_strong_centering_iff B hm).mpr
    exact ⟨h,hz,fun n u => hi.comp measurable_id (Measurable.of_eval (fun i : Fin n => measurable_pi_apply (u i)))⟩

theorem source_brownian_correlated_coordinates :
    ∃ B : ℝ≥0 → ℝ × BrownianSourceVectorSample 2 → Fin 2 → ℝ,
      let P := (gaussianReal 0 1).prod (brownianSourceVectorProbability 2)
      IsFrenchSourceBrownian 2 P B ∧
      HasLaw (fun p => B 0 p 0) (gaussianReal 0 1) P ∧
      (∀ p, B 0 p 0=B 0 p 1) ∧
      ∀ s t, covariance (fun p => B s p 0) (fun p => B t p 1) P=1 := by
  let μ := gaussianReal 0 1
  let ν := brownianSourceVectorProbability 2
  let P := μ.prod ν
  let W := sourceCenteredProcess (brownianSourceVectorModel 2)
  let X := fun t (p : ℝ × BrownianSourceVectorSample 2) => W t p.2
  let Z := (Prod.fst : ℝ × BrownianSourceVectorSample 2 → ℝ)
  let B := fun t p (i : Fin 2) => X t p i+Z p
  have hW := (englishBrownian_actual_vector_model 2).center
  have hW0 (ω) : W 0 ω=0 := sub_self _
  have hX : IsEnglishSourceBrownian 2 P X := hW.comp_measurePreserving _ measurePreserving_snd
  have hX0 (p) : X 0 p=0 := hW0 _
  have hXz : ∀ᵐ p ∂P,X 0 p=0 := ae_of_all _ hX0
  have hB := hX.add_random_start (fun p (_ : Fin 2) => Z p) (Measurable.of_eval fun _ => measurable_fst)
  have hz (p) : B 0 p=fun _ => Z p := by funext i;change X 0 p i+Z p=_;rw [hX0];simp
  have he (r p) : sourceCenteredProcess B r p=X r p := by funext i; simp [sourceCenteredProcess,B,X,W,Z]
  have hf : IsFrenchSourceBrownian 2 P B := by
    refine ⟨hB,fun n u => ?_⟩
    have hh := indepFun_prod (μ:=μ) (ν:=ν) (X:=fun x : ℝ => fun _ : Fin 2 => x)
      (Y:=fun ω (i : Fin n) => W (u i) ω) (Measurable.of_eval fun _ => measurable_id)
      (Measurable.of_eval fun i => hW.measurable (u i))
    simpa only [show B 0 = fun p _ => Z p from funext hz,he] using hh
  have hL : HasLaw Z (gaussianReal 0 1) P := measurePreserving_fst.hasLaw
  refine ⟨B,hf,hL.congr (ae_of_all _ fun p => congrFun (hz p) 0),
    fun p => (congrFun (hz p) 0).trans (congrFun (hz p) 1).symm,?_⟩
  intro s t
  have hZ2 := hL.hasGaussianLaw.memLp_two
  have hX2 (r i) := ((hX.zeroStart_isGaussianProcess hXz).hasGaussianLaw_eval r).eval i |>.memLp_two
  have hZI (r i) : IndepFun Z (fun p => X r p i) P :=
    indepFun_prod measurable_id ((measurable_pi_apply i).comp (hW.measurable r))
  have hv : covariance Z Z P=1 := by rw [covariance_self hL.aemeasurable,hL.variance_eq];norm_num
  have h01 := hX.zeroStart_coordinate_covariance hXz (0:Fin 2) 1 s t
  change covariance ((fun p => X s p 0)+Z) ((fun p => X t p 1)+Z) P=1
  rw [covariance_add_right ((hX2 s 0).add hZ2) (hX2 t 1) hZ2,covariance_add_left (hX2 s 0) hZ2 (hX2 t 1),
    covariance_add_left (hX2 s 0) hZ2 hZ2,h01,(hZI t 1).covariance_eq_zero hZ2 (hX2 _ _),
    (hZI s 0).symm.covariance_eq_zero (hX2 _ _) hZ2,hv]
  norm_num

end ProSto.Brownian
