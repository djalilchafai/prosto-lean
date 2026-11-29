import ProSto.Martingales.RandomStoppingSourceUniformIntegrability
import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SimpleWalkSymmetricIncrementLaw
import Mathlib.Probability.Process.HittingTime

/-! A level different from the initial expectation precludes all three
Doob alternatives. The simple symmetric integer walk has infinite mean
hitting time under its actual increment law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem source_first_hit_doob_obstruction {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (M : ℕ → Ω → ℝ) (hM : Martingale M F P) (x : ℝ) (hx : x ≠ ∫ ω, M 0 ω ∂P) :
    let T := hittingAfter M {x} 0
    IsStoppingTime F T ∧
      ((∀ᵐ ω ∂P, T ω ≠ ⊤) → stoppedValue M T =ᵐ[P] fun _ => x) ∧
      ¬SourceDoobStoppingAlternative P F M T ∧
      ((¬∀ᵐ ω ∂P, T ω ≠ ⊤) ∨ ¬UniformIntegrable (stoppedProcess M T) 1 P) := by
  classical
  intro T
  have hT : IsStoppingTime F T := hM.stronglyAdapted.adapted.isStoppingTime_hittingAfter (measurableSet_singleton x)
  have he (hf : ∀ᵐ ω ∂P, T ω ≠ ⊤) : stoppedValue M T =ᵐ[P] fun _ => x :=
    hf.mono fun _ h => hittingAfter_mem_set_of_ne_top h
  have hnot : ¬SourceDoobStoppingAlternative P F M T := by
    intro ha
    have hf := (source_stopping_alternatives_ae_finite_uniformIntegrable P F M hM.integrable
      (fun n => ((hM.stronglyAdapted n).mono (F.le n)).measurable) T hT ha).1
    have hm := (((doobStopping_full_source_theorem P F M T hT).1 hM).2.2 ha).2
    apply hx
    simpa using (integral_congr_ae (he hf)).symm.trans hm
  exact ⟨hT,he,hnot,or_iff_not_imp_left.mpr (fun h hu => hnot (Or.inr (Or.inl ⟨not_not.mp h,hu⟩)))⟩

theorem source_symmetric_integer_walk_first_hit_mean {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ξ n)) (hi : iIndepFun ξ P)
    (hl : ∀ n, HasLaw (ξ n) simpleWalkSymmetricIncrementLaw P)
    (start target : ℤ) (hne : target ≠ start) :
    let M := fun n ω => simpleWalkPath ξ n ω + (start : ℝ)
    let F := Filtration.natural M
      (fun n => ((simpleWalkPath_measurable ξ hm n).add measurable_const).stronglyMeasurable)
    let T := hittingAfter M {(target : ℝ)} 0
    Martingale M F P ∧ IsStoppingTime F T ∧
      (∀ n, P[(fun ω => |M (n+1) ω - M n ω|) | F n] =ᵐ[P] fun _ => 1) ∧
      (∫⁻ ω, sourceStoppingTimeValue T ω ∂P) = ⊤ ∧
      ((¬∀ᵐ ω ∂P, T ω ≠ ⊤) ∨ ¬UniformIntegrable (stoppedProcess M T) 1 P) := by
  intro M F T
  have hg (n : ℕ) := simpleWalk_increment_law_properties _ (hl n)
  have hI (n : ℕ) : Integrable (ξ n) P := by
    apply (integrable_const (1:ℝ)).mono' (hm n).aestronglyMeasurable
    filter_upwards [(hg n).1] with ω hω
    rcases hω with h|h <;> simp [h]
  have h := source_independent_sum_martingale P ξ hm hi hI start 0 (fun n => (hg n).2)
  have hM : Martingale M F P := by simpa [M,F] using h.2.2.2.2.2.2.1
  have h0 : M 0 = fun _ => (start : ℝ) := funext h.1
  have hne' : (target : ℝ) ≠ ∫ ω, M 0 ω ∂P := by rw [h0,integral_const]; simpa using hne
  obtain ⟨hst,_,hn,hu⟩ := source_first_hit_doob_obstruction P F M hM target hne'
  have osc (n : ℕ) : P[(fun ω => |M (n+1) ω - M n ω|) | F n] =ᵐ[P] fun _ => 1 := by
    have step : (fun ω => |M (n+1) ω - M n ω|) =ᵐ[P] fun _ => 1 := by
      filter_upwards [(hg n).1] with ω hω
      rw [show M (n+1) ω = M n ω + ξ n ω from h.2.1 n ω,add_sub_cancel_left]
      rcases hω with h|h <;> simp [h]
    exact (condExp_congr_ae (m:=F n) step).trans (by rw [condExp_const (F.le n)])
  refine ⟨hM,hst,osc,?_,hu⟩
  by_contra hfin
  exact hn (Or.inr (Or.inr ⟨1,lt_top_iff_ne_top.mpr hfin,fun n => (osc n).le⟩))

end ProSto.Martingales
