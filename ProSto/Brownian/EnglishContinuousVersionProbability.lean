import ProSto.Brownian.KolmogorovContinuousVersions
import ProSto.Basics.UniformFairBitsModels

/-! English D25. The missing probability-one predicate and the two
probability-one conclusions for real and rational nonnegative times. -/
open MeasureTheory Set ProSto.Basics
open scoped NNReal NNRat ENNReal
noncomputable section
namespace ProSto.Brownian

theorem english_continuous_versions_probability_one {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [T2Space E] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → E) (hm : ∀ t, MeasurableSet {ω | X t ω = Y t ω})
    (hX : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (hY : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) :
    (∀ t, P {ω | X t ω = Y t ω} = 1) ↔
      (∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) ∧
      P {ω | ∀ t, X t ω = Y t ω} = 1 ∧ P {ω | ∀ q : ℚ≥0, X q ω = Y q ω} = 1 := by
  constructor
  · intro h
    have e (t) : X t =ᵐ[P] Y t := (mem_ae_iff_prob_eq_one (hm t)).mpr (h t)
    have H := kolcon_continuous_versions_indistinguishable P X Y hX hY e
    have full {A : Set Ω} (ha : ∀ᵐ ω ∂P, ω ∈ A) : P A = 1 := by
      calc P A = P univ := measure_congr (ha.mono fun _ hh => propext ⟨fun _ => trivial,fun _ => hh⟩)
           _ = 1 := measure_univ
    exact ⟨H,full H,full (H.mono fun _ hw q => hw q)⟩
  · rintro ⟨H,_,_⟩ t
    exact (mem_ae_iff_prob_eq_one (hm t)).mp (H.mono fun _ h => h t)

theorem english_continuous_versions_positive_probability_insufficient :
    ∃ X Y : ℝ≥0 → Fin 2 → ℝ, (∀ ω, Continuous (fun t => X t ω) ∧ Continuous (fun t => Y t ω)) ∧
      (∀ t, fairBitLaw {ω | X t ω = Y t ω} = 1/2) ∧
      fairBitLaw {ω | ∀ t, X t ω = Y t ω} = 1/2 := by
  let X := fun (_ : ℝ≥0) (_ : Fin 2) => (0:ℝ)
  let Y := fun (_ : ℝ≥0) (b : Fin 2) => if b = 0 then (0:ℝ) else 1
  have he (t) : {ω | X t ω = Y t ω} = {0} := by ext ω; fin_cases ω <;> simp [X,Y]
  have ha : {ω | ∀ t, X t ω = Y t ω} = {0} := by ext ω; fin_cases ω <;> simp [X,Y]
  have hmass : fairBitLaw {0} = 1/2 := by norm_num [fairBitLaw,Measure.add_apply,Measure.dirac_apply]
  exact ⟨X,Y,fun _ => ⟨continuous_const,continuous_const⟩,fun t => (he t) ▸ hmass,ha ▸ hmass⟩

end ProSto.Brownian
