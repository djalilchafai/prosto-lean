import Mathlib.Probability.Independence.CharacteristicFunction

/-! Moment-free factorization of the actual finite linear form in the
Darmois–Skitovich assertion, `ch-gaussiennes.tex:393–399`.
This is a prerequisite only, not the Gaussian characterization. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichLinearForm {ι Ω : Type*} [Fintype ι]
    (a : ι → ℝ) (X : ι → Ω → ℝ) (ω : Ω) : ℝ := ∑ i, a i * X i ω

theorem darmoisSkitovichLinearForm_aemeasurable {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω)
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P) (a : ι → ℝ) :
    AEMeasurable (darmoisSkitovichLinearForm a X) P := by
  classical
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ => (hm i).const_mul (a i)

theorem darmoisSkitovich_linearForm_charFun {ι Ω : Type*}
    [Fintype ι] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ι → Ω → ℝ) (hm : ∀ i, AEMeasurable (X i) P)
    (hi : iIndepFun X P) (a : ι → ℝ) (t : ℝ) :
    charFun (P.map (darmoisSkitovichLinearForm a X)) t =
      ∏ i, charFun (P.map (X i)) (a i * t) := by
  classical
  let Y : ι → Ω → ℝ := fun i ω => a i * X i ω
  have hY : iIndepFun Y P := hi.comp (fun (i : ι) (x : ℝ) => a i * x) (fun _ => by fun_prop)
  have he := congrFun (hY.charFun_map_fun_sum_eq_prod
    (fun i => (hm i).const_mul (a i))) t
  change charFun (P.map (darmoisSkitovichLinearForm a X)) t = _ at he
  rw [he]
  simp only [Finset.prod_apply]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [Y, smul_eq_mul] using charFun_map_smul_comp (hm i) (a i) t

end ProSto.Gaussian
