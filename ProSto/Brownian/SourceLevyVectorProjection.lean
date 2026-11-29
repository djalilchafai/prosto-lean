import ProSto.Brownian.BmdmFullSourceTheorem
import ProSto.Brownian.BmFourierLaplaceVectorUniqueness

/-! Project the coordinate martingale and compensated-product properties
onto every real linear form, without joint Gaussian or increment assumptions. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

private theorem finite_martingale_sum {ι : Type*} (S : Finset ι) (M : ι → ℝ≥0 → Ω → ℝ)
    (h : ∀ i, Martingale (M i) F P) : Martingale (fun t ω => ∑ i ∈ S, M i t ω) F P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact martingale_zero ℝ F P
  | insert i S hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem levy_project_coordinate_martingales
    (hm : ∀ i, Martingale (fun t ω => B t ω i) F P)
    (hprod : ∀ i j, Martingale (fun t ω => B t ω i*B t ω j-(t:ℝ)*(if i=j then 1 else 0)) F P)
    (u : Fin d → ℝ) :
    let Y := fun t ω => sourceBrownianDot u (B t ω)
    let c := sourceBrownianFrequencySquare u
    Martingale Y F P ∧ (∀ t, MemLp (Y t) 2 P) ∧
      Martingale (fun t ω => (Y t ω)^2-(t:ℝ)*c) F P := by
  let Y := fun t ω => sourceBrownianDot u (B t ω)
  have hY : Martingale Y F P := finite_martingale_sum Finset.univ
    (fun i t ω => u i * B t ω i) (fun i => (hm i).smul (u i))
  have h2 (i t) : MemLp (fun ω => B t ω i) 2 P := by
    apply (memLp_two_iff_integrable_sq (((hm i).1 t).mono (F.le t)).aestronglyMeasurable).mpr
    have h := ((hprod i i).integrable t).add (integrable_const (μ := P) (t:ℝ))
    simpa only [ite_true,mul_one,Pi.add_def,sub_add_cancel,pow_two,Pi.mul_apply] using h
  have hY2 (t) : MemLp (Y t) 2 P := memLp_finsetSum Finset.univ (fun i _ => (h2 i t).const_mul (u i))
  let Z := fun i j t ω => (u i*u j)*(B t ω i*B t ω j-(t:ℝ)*(if i=j then 1 else 0))
  have hZ : Martingale (fun t ω => ∑ i,∑ j,Z i j t ω) F P := finite_martingale_sum Finset.univ _
    (fun i => finite_martingale_sum Finset.univ _ (fun j => (hprod i j).smul (u i*u j)))
  refine ⟨hY,hY2,?_⟩
  convert hZ using 1
  funext t ω
  simp only [Y,Z,sourceBrownianDot,sourceBrownianFrequencySquare,pow_two,Finset.sum_mul,
    Finset.mul_sum,mul_sub,Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  · apply Finset.sum_congr rfl;intro i _
    simp only [mul_ite, mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring

end ProSto.Brownian
