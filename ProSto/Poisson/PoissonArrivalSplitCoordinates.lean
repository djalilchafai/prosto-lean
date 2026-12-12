import ProSto.Poisson.PoissonArrivalOrderedDensity
import ProSto.Poisson.PoissonUniformOrderStatisticDensity
import Mathlib.Order.Fin.InsertNth

/-! Splitting off the last arrival, as required by the printed conditional
density ratio. The equivalence preserves the actual product Lebesgue measure. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonArrivalSplitEquiv (n : ℕ) : (Fin (n+1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)

theorem poissonArrivalSplitEquiv_inverse (n : ℕ) (t : ℝ) (w : Fin n → ℝ) :
    (poissonArrivalSplitEquiv n).symm (t, w) = (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) := by
  simp [poissonArrivalSplitEquiv, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

theorem poissonArrivalSplitEquiv_preserves_volume (n : ℕ) :
    MeasurePreserving (poissonArrivalSplitEquiv n) volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
  exact measurePreserving_piFinSuccAbove (fun _ => volume) (Fin.last n)

theorem poisson_arrival_snoc_cone (n : ℕ) (t : ℝ) (w : Fin n → ℝ) :
    (0 < (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) 0 ∧ StrictMono ((Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t))) ↔
      0 < t ∧ w ∈ poissonUniformSimplex n t := by
  constructor
  · rintro ⟨h0, hs⟩
    have hp (i : Fin (n+1)) : 0 < (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) i := lt_of_lt_of_le h0 (hs.monotone (Fin.zero_le i))
    refine ⟨by simpa using hp (Fin.last n), ?_⟩
    change StrictMono w ∧ w ∈ Set.univ.pi (fun _ => Ioo 0 t)
    constructor
    · intro i j hij
      simpa using hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro i _
      exact ⟨by simpa using hp i.castSucc,
        by simpa using hs (Fin.castSucc_lt_last i)⟩
  · rintro ⟨ht, hs, hw⟩
    have hp (i : Fin n) : 0 < w i ∧ w i < t := hw i (Set.mem_univ _)
    have hstrict : StrictMono (Fin.snoc (α := fun _ : Fin (n+1) => ℝ) w t) := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      by_cases hlast : i.succ = Fin.last n
      · simpa only [hlast, Fin.snoc_last, Fin.snoc_castSucc] using (hp i).2
      · have hlt : i.val+1 < n := by
          have hn : i.val+1 ≠ n := fun h => hlast (Fin.ext h)
          have hi := i.isLt
          omega
        let j : Fin n := ⟨i.val+1, hlt⟩
        have hej : i.succ = j.castSucc := Fin.ext rfl
        rw [hej, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hs (show i < j by change i.val < i.val+1; omega)
    refine ⟨?_, hstrict⟩
    cases n with
    | zero => simpa only [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using ht
    | succ n => simpa using (hp 0).1

theorem poissonArrivalOrderedDensity_measurable (rate : ℝ) (n : ℕ) :
    Measurable (poissonArrivalOrderedDensity rate n) := by
  classical
  have hS : MeasurableSet {t : Fin (n+1) → ℝ | 0 < t 0 ∧ StrictMono t} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
      (poisson_strict_order_measurable (n+1))
  exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
    (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply (Fin.last n))).neg))).ite
      hS measurable_const

end ProSto.Poisson
