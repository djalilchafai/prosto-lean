import ProSto.Brownian.DonskerTruncationTail

/-! The actual centered truncation residual retains independence, identical
laws, zero means and its original-space L² integrability. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donskerCenteredTail_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (m n : ℕ) :
    IdentDistrib (donskerCenteredTail P X m n) (donskerCenteredTail P X m 0) P P :=
  (heq n).comp (u := fun x => x - (donskerTruncate m x - ∫ z, donskerTruncate m (X 0 z) ∂P))
    (measurable_id.sub ((donskerTruncate_measurable m).sub_const _))

theorem donskerCenteredTail_independent {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℝ) (hi : iIndepFun X P) (m : ℕ) :
    iIndepFun (donskerCenteredTail P X m) P :=
  hi.comp (fun _ x => x - (donskerTruncate m x - ∫ z, donskerTruncate m (X 0 z) ∂P))
    (fun _ => measurable_id.sub ((donskerTruncate_measurable m).sub_const _))

theorem donskerCenteredTail_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (heq : ∀ n, IdentDistrib (X n) (X 0) P P) (hL2 : MemLp (X 0) 2 P)
    (hc : (∫ ω, X 0 ω ∂P) = 0) (m n : ℕ) :
    (∫ ω, donskerCenteredTail P X m n ω ∂P) = 0 := by
  have hi : Integrable (X n) P := ((heq n).memLp_iff.mpr hL2).integrable (by norm_num)
  have ht : Integrable (donskerCenteredTruncate P X m n) P :=
    (donskerCenteredTruncate_memLp P X hm m n 1).integrable (by norm_num)
  unfold donskerCenteredTail
  rw [integral_sub hi ht, (heq n).integral_eq,
    donskerCenteredTruncate_mean_zero P X hm heq m n, hc, sub_self]

end ProSto.Brownian
