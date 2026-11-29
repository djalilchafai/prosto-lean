import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Process.Filtration

/-! A generic source Brownian bridge: joint Gaussian coordinate-time laws and
zero increment/past covariance give independence from the entire natural
past, via finite-coordinate linear maps and product-past measurability. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem gaussian_vector_increment_indep_natural
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (hG : IsGaussianProcess (fun p : Fin d × ℝ≥0 => fun ω => B p.2 ω p.1) P)
    (s t : ℝ≥0)
    (hcov : ∀ (i j : Fin d) (u : Iic s),
      covariance (fun ω => B t ω i-B s ω i) (fun ω => B u ω j) P = 0) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
      ((Filtration.natural B (fun r => (hm r).stronglyMeasurable)) s) P := by
  let X : Fin d → Ω → ℝ := fun i ω => B t ω i-B s ω i
  let Y : (Fin d × Iic s) → Ω → ℝ := fun p ω => B p.2 ω p.1
  have hXY : IsGaussianProcess (Sum.elim X Y) P := by
    apply hG.of_isGaussianProcess
    rintro (i | p)
    · refine ⟨{(i,t), (i,s)},
        {toFun x := x ⟨(i,t), by simp⟩-x ⟨(i,s), by simp⟩
         map_add' x y := by simp; ring
         map_smul' c x := by simp; ring}, fun ω => rfl⟩
    · refine ⟨{(p.1, (p.2 : ℝ≥0))},
        {toFun x := x ⟨(p.1, (p.2 : ℝ≥0)), by simp⟩
         map_add' x y := by simp
         map_smul' c x := by simp}, fun ω => rfl⟩
  have hX (i : Fin d) : Measurable (X i) :=
    ((measurable_pi_apply i).comp (hm t)).sub ((measurable_pi_apply i).comp (hm s))
  have hY (p : Fin d × Iic s) : Measurable (Y p) := (measurable_pi_apply p.1).comp (hm p.2)
  have hind := hXY.indepFun_of_covariance_eq_zero (fun i => (hX i).aemeasurable)
    (fun p => (hY p).aemeasurable) (fun i p => hcov i p.1 p.2)
  let R : ((Fin d × Iic s) → ℝ) → Iic s → Fin d → ℝ := fun f u i => f (i,u)
  have hR : Measurable R := Measurable.of_eval (fun u => Measurable.of_eval (fun i => measurable_pi_apply _))
  have hh := hind.comp measurable_id hR
  have hI := (IndepFun_iff_Indep _ _ _).mp hh
  simp only [X, Y, R, Function.comp_def, id_eq] at hI
  rw [Filtration.natural_eq_comap]
  convert hI using 1

/-- Vector-valued Gaussian-process wrapper; finite scalar coordinate-time
Gaussianity is derived by explicit continuous-linear coordinate selection. -/
theorem gaussian_vector_process_increment_indep_natural
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (hG : IsGaussianProcess B P) (s t : ℝ≥0)
    (hcov : ∀ (i j : Fin d) (u : Iic s),
      covariance (fun ω => B t ω i-B s ω i) (fun ω => B u ω j) P = 0) :
    Indep (MeasurableSpace.comap (fun ω => B t ω-B s ω) inferInstance)
      ((Filtration.natural B (fun r => (hm r).stronglyMeasurable)) s) P := by
  apply gaussian_vector_increment_indep_natural P d B hm _ s t hcov
  apply hG.of_isGaussianProcess
  intro p
  refine ⟨{p.2},
    {toFun x := x ⟨p.2, by simp⟩ p.1
     map_add' x y := by simp
     map_smul' c x := by simp}, fun ω => rfl⟩

end ProSto.Brownian
