import ProSto.Brownian.BrownianNowhereDifferentiableSmallBall
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic

/-! The three genuinely independent Gaussian increments give a cubic
small-ball bound. Independence is derived from the actual Brownian grids by
the caller; no target path-regularity event is assumed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Brownian

lemma brownianNowhere_independent_triple_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Fin 3 → Ω → ℝ) (hi : iIndepFun Y P)
    (v : ℝ≥0) (hv : 0<v) (hl : ∀ i, HasLaw (Y i) (gaussianReal 0 v) P)
    (C : ℝ) (hC : 0≤C) :
    P.real {ω | ∀ i : Fin 3, |Y i ω|≤C*v}≤(2*C*Real.sqrt (v : ℝ))^3 := by
  let A : Set ℝ := {x : ℝ | |x|≤C*v}
  have hA : MeasurableSet A := measurableSet_le continuous_abs.measurable measurable_const
  have hh := hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => A) (fun _ _ => hA)
  have hr := congrArg ENNReal.toReal hh
  have hset : (⋂ i ∈ (Finset.univ : Finset (Fin 3)), Y i ⁻¹' A)={ω | ∀ i : Fin 3, |Y i ω|≤C*v} := by
    ext ω
    simp [A]
  rw [hset] at hr
  have he (i : Fin 3) : P.real (Y i ⁻¹' A)=(gaussianReal 0 v).real A := by
    rw [←(hl i).map_eq,map_measureReal_apply_of_aemeasurable (hl i).aemeasurable hA]
  simp only [ENNReal.toReal_prod,←measureReal_def,he,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] at hr
  rw [hr]
  exact pow_le_pow_left₀ measureReal_nonneg (brownianNowhere_gaussian_mesh_small_ball v hv C hC) 3

end ProSto.Brownian
