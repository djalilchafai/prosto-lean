import ProSto.Basics.ConvergenceRelationsFull

/-! The archived expectation decomposition of the characteristic function,
ch-rappels.tex line 419. -/
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace ProSto.Basics

/-- The cosine and sine are integrable on the original space, and their
expectations are the real and imaginary components of the characteristic function. -/
theorem archived_vector_characteristic_expectations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (hm : Measurable X) (t : EuclideanSpace ℝ (Fin d)) :
    let Y := fun ω => inner ℝ t (X ω)
    Integrable (fun ω => Real.cos (Y ω)) P ∧ Integrable (fun ω => Real.sin (Y ω)) P ∧
      charFun (P.map X) t = (∫ ω, Real.cos (Y ω) ∂P : ℝ) +
        Complex.I * (∫ ω, Real.sin (Y ω) ∂P : ℝ) := by
  intro Y
  let F := fun ω => Complex.exp ((Y ω : ℝ) * Complex.I)
  have im : Integrable F P := by
    apply (integrable_const (1 : ℝ)).mono' (by dsimp [F,Y]; fun_prop)
    exact ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I (Y ω)).le
  have hr (ω : Ω) : (F ω).re = Real.cos (Y ω) := Complex.exp_ofReal_mul_I_re _
  have hi (ω : Ω) : (F ω).im = Real.sin (Y ω) := Complex.exp_ofReal_mul_I_im _
  have ir : Integrable (fun ω => (F ω).re) P := im.re
  have ii : Integrable (fun ω => (F ω).im) P := im.im
  refine ⟨by simpa only [hr] using ir,by simpa only [hi] using ii,?_⟩
  have he : charFun (P.map X) t = ∫ ω, F ω ∂P := by
    rw [charFun_apply,integral_map hm.aemeasurable (by fun_prop)]
    simp only [F,Y,real_inner_comm (X _) t]
  have re : (∫ ω, F ω ∂P).re = ∫ ω, (F ω).re ∂P := (integral_re im).symm
  have img : (∫ ω, F ω ∂P).im = ∫ ω, (F ω).im ∂P := (integral_im im).symm
  rw [he,← Complex.re_add_im (∫ ω, F ω ∂P),re,img]
  simp only [hr,hi,mul_comm Complex.I]

end ProSto.Basics
