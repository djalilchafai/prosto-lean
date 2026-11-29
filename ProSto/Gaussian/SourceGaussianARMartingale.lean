import ProSto.Gaussian.SourceGaussianARInnovationMatrix
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-! The natural-filtration martingale criterion in the Gaussian AR(1)
example, `ch-gaussiennes.tex`, line 885. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory Matrix

namespace ProSto.Gaussian

private theorem ar_next_innovation_independent_past
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (X ε : ℕ → Ω → ℝ)
    (hi : iIndepFun ε P) (hm : ∀ k, AEMeasurable (ε k) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω)
    (n : ℕ) :
    IndepFun (ε (n + 1)) (fun ω (j : Set.Iic n) => X j.val ω) P := by
  let s : Finset ℕ := {n + 1}
  let t := Finset.range (n + 1)
  have hdis : Disjoint s t := by simp [s, t]
  have hind := hi.indepFun_finset₀ s t hdis hm
  let next := fun z : s → ℝ => z ⟨n + 1, by simp [s]⟩
  let T := gaussianARInnovationMatrix θ n
  let past (z : t → ℝ) (j : Set.Iic n) :=
    (T⁻¹ *ᵥ (fun k : Fin (n + 1) => z ⟨k.val, Finset.mem_range.mpr k.isLt⟩))
      ⟨j.val, Nat.lt_succ_of_le j.prop⟩
  have hnext : Measurable next := measurable_pi_apply _
  have hpast : Measurable past := by
    apply Measurable.of_eval
    intro j
    unfold past Matrix.mulVec dotProduct
    exact Finset.measurable_sum _ (fun k _ => measurable_const.mul (measurable_pi_apply _))
  have hh := hind.comp hnext hpast
  have hu : IsUnit T.det := (gaussianARInnovationMatrix_triangular_det θ n).2 ▸ isUnit_one
  apply hh.congr Filter.EventuallyEq.rfl
  filter_upwards [gaussianAR_innovations_eq_matrix_mulVec_ae P θ X ε h0 hs] with ω hω
  funext j
  change (T⁻¹ *ᵥ (fun k : Fin (n + 1) => ε k.val ω)) _ = X j.val ω
  rw [hω n, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

/-- The criterion for arbitrary independent centered integrable innovations,
provided the initial observation is nonzero with positive probability. -/
theorem centeredAR_martingale_iff_coefficient_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hi : iIndepFun ε P) (heI : ∀ k, Integrable (ε k) P)
    (hm : ∀ k, (∫ ω, ε k ω ∂P) = 0) (hnontrivial : ¬ (X 0 =ᵐ[P] fun _ => 0))
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω) :
    Martingale X (Filtration.natural X (fun k => (hXm k).stronglyMeasurable)) P ↔ θ = 1 := by
  let F := Filtration.natural X (fun k => (hXm k).stronglyMeasurable)
  have had : StronglyAdapted F X := Filtration.stronglyAdapted_natural _
  have hI : ∀ k, Integrable (X k) P := by
    intro k
    induction k with
    | zero => exact (heI 0).congr h0.symm
    | succ n ih => exact ((ih.const_mul θ).add (heI (n + 1))).congr (Filter.EventuallyEq.symm (hs n))
  have hpred (n : ℕ) : P[X (n + 1) | F n] =ᵐ[P] fun ω => θ * X n ω := by
    have hind := ar_next_innovation_independent_past P θ X ε hi (fun k => (heI k).aemeasurable) h0 hs n
    let z := fun ω => X (n + 1) ω - θ * X n ω
    have heq : ε (n + 1) =ᵐ[P] z := by
      filter_upwards [hs n] with ω hω
      dsimp [z]
      linarith
    have hzm : Measurable z := (hXm _).sub (measurable_const.mul (hXm _))
    have hInd : Indep (MeasurableSpace.comap z inferInstance) (F n) P := by
      rw [show F n = MeasurableSpace.comap (fun ω (j : Set.Iic n) => X j.val ω) inferInstance from
        Filtration.natural_eq_comap _ _ _]
      exact (IndepFun_iff_Indep _ _ P).mp (hind.congr heq Filter.EventuallyEq.rfl)
    have hzero : P[ε (n + 1) | F n] =ᵐ[P] fun _ => 0 := by
      have h := condExp_indep_eq hzm.comap_le (F.le n)
        (measurable_iff_comap_le.mpr (le_rfl : MeasurableSpace.comap z inferInstance ≤ _)).stronglyMeasurable hInd
      rw [← integral_congr_ae heq, hm] at h
      exact (condExp_congr_ae heq).trans h
    have hx := condExp_of_stronglyMeasurable (F.le n) ((had n).const_mul θ) ((hI n).const_mul θ)
    have hAdd := condExp_add ((hI n).const_mul θ) (heI (n + 1)) (F n)
    have hr := condExp_congr_ae (m := F n) (hs n)
    filter_upwards [hr, hAdd, hzero] with ω hrω ha hz
    exact hrω.trans (ha.trans (by simp [hx, hz]))
  constructor
  · intro h
    have hθ := (hpred 0).symm.trans (h.condExp_ae_eq (Nat.zero_le 1))
    by_contra hne
    apply hnontrivial
    filter_upwards [hθ] with ω hω
    apply (mul_eq_zero.mp (show (θ - 1) * X 0 ω = 0 by
      change θ * X 0 ω = X 0 ω at hω
      linarith)).resolve_left (sub_ne_zero.mpr hne)
  · intro hθ
    apply martingale_nat had hI
    intro n
    simpa [hθ] using (hpred n).symm

/-- The actual Gaussian AR(1) observations form a martingale in their own
natural filtration exactly when the autoregressive coefficient equals one. -/
theorem gaussianAR_martingale_iff_coefficient_one
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω) :
    Martingale X (Filtration.natural X (fun k => (hXm k).stronglyMeasurable)) P ↔ θ = 1 := by
  have heI (k : ℕ) : Integrable (ε k) P :=
    (hε k).integrable ((memLp_id_gaussianReal 2).integrable (by norm_num))
  have hm (k : ℕ) : (∫ ω, ε k ω ∂P) = 0 := (hε k).integral_eq.trans integral_id_gaussianReal
  apply centeredAR_martingale_iff_coefficient_one P θ X ε hXm hi heI hm _ h0 hs
  let := nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : NNReal) ≠ 0)
  have hne : ∀ᵐ ω ∂P, X 0 ω ≠ 0 :=
    ((hε 0).congr h0).ae_iff (by fun_prop) |>.mpr ((gaussianReal 0 1).ae_ne 0)
  intro hz
  obtain ⟨ω, hω, hω'⟩ := (hne.and hz).exists
  exact hω hω'

end ProSto.Gaussian
