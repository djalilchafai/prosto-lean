import ProSto.Gaussian.DarmoisSkitovichCharacteristicFactorization

/-! The actual characteristic-function equation from the two independence
hypotheses of `ch-gaussiennes.tex:393–399`. No moment or nonvanishing premise.
This does not assert the Gaussian characterization. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_actual_functional_equation {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a b : ι → ℝ)
    (hab : IndepFun (darmoisSkitovichLinearForm a X)
      (darmoisSkitovichLinearForm b X) P) (s t : ℝ) :
    (∏ i, charFun (P.map (X i)) (a i * s + b i * t)) =
      (∏ i, charFun (P.map (X i)) (a i * s)) *
      (∏ i, charFun (P.map (X i)) (b i * t)) := by
  classical
  have hscale := hab.comp (show Measurable (fun x : ℝ => s * x) by fun_prop)
    (show Measurable (fun x : ℝ => t * x) by fun_prop)
  have he := congrFun (hscale.charFun_map_fun_add_eq_mul
    ((darmoisSkitovichLinearForm_aemeasurable P X hm a).const_mul s)
    ((darmoisSkitovichLinearForm_aemeasurable P X hm b).const_mul t)) 1
  have hsum : (fun ω => s * darmoisSkitovichLinearForm a X ω +
      t * darmoisSkitovichLinearForm b X ω) =
      darmoisSkitovichLinearForm (fun i => a i * s + b i * t) X := by
    funext ω
    simp only [darmoisSkitovichLinearForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsa : (fun ω => s * darmoisSkitovichLinearForm a X ω) =
      darmoisSkitovichLinearForm (fun i => a i * s) X := by
    funext ω
    simp only [darmoisSkitovichLinearForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htb : (fun ω => t * darmoisSkitovichLinearForm b X ω) =
      darmoisSkitovichLinearForm (fun i => b i * t) X := by
    funext ω
    simp only [darmoisSkitovichLinearForm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change charFun (P.map (fun ω => s * darmoisSkitovichLinearForm a X ω +
    t * darmoisSkitovichLinearForm b X ω)) 1 =
    charFun (P.map (fun ω => s * darmoisSkitovichLinearForm a X ω)) 1 *
    charFun (P.map (fun ω => t * darmoisSkitovichLinearForm b X ω)) 1 at he
  rw [hsum, hsa, htb, darmoisSkitovich_linearForm_charFun P X hm hi,
    darmoisSkitovich_linearForm_charFun P X hm hi,
    darmoisSkitovich_linearForm_charFun P X hm hi] at he
  simpa only [mul_one] using he

end ProSto.Gaussian
