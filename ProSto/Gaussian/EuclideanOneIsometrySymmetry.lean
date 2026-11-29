import ProSto.Gaussian.RademacherEuclideanSourceRemarks

/-! The general one-dimensional symmetry assertion in
`ch-gaussiennes.tex:381–382`, separate from the concrete counterexample. -/
open MeasureTheory
noncomputable section
namespace ProSto.Gaussian

theorem realLinearIsometry_eq_id_or_neg (U : ℝ ≃ₗᵢ[ℝ] ℝ) :
    (∀ x, U x = x) ∨ (∀ x, U x = -x) := by
  have hn := U.norm_map 1
  have hs : (U 1)^2 = 1 := by
    have h := congrArg (fun t : ℝ => t^2) hn
    simp only [Real.norm_eq_abs] at h
    norm_num at h
    rcases h with h | h <;> rw [h] <;> norm_num
  have hu : U 1 = 1 ∨ U 1 = -1 := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    simpa using hs
  have hl (x : ℝ) : U x = x*U 1 := by simpa using U.map_smul x (1 : ℝ)
  rcases hu with h | h
  · exact Or.inl (fun x => by rw [hl,h,mul_one])
  · exact Or.inr (fun x => by rw [hl,h,mul_neg_one])

theorem euclideanOneLinearIsometry_eq_id_or_neg
    (U : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)) :
    (∀ x, U x = x) ∨ (∀ x, U x = -x) := by
  let e := rademacherSourceRealEuclidean
  let V : ℝ ≃ₗᵢ[ℝ] ℝ := (e.trans U).trans e.symm
  rcases realLinearIsometry_eq_id_or_neg V with h | h
  · left
    intro x
    have he := congrArg e (h (e.symm x))
    simpa [V] using he
  · right
    intro x
    have he := congrArg e (h (e.symm x))
    simpa [V] using he

theorem euclideanOne_isometry_invariant_iff_neg
    (ν : Measure (EuclideanSpace ℝ (Fin 1))) :
    (∀ U : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1), ν.map U = ν) ↔
      ν.map (fun x => -x) = ν := by
  constructor
  · intro h
    exact h (LinearIsometryEquiv.neg ℝ)
  · intro h U
    rcases euclideanOneLinearIsometry_eq_id_or_neg U with hi | hn
    · have he : (U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = id := funext hi
      rw [he,Measure.map_id]
    · have he : (U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) = fun x => -x := funext hn
      rw [he]
      exact h

end ProSto.Gaussian
