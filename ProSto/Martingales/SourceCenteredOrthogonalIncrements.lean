import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-! Centered martingale increments and their orthogonality to the entire past L² space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ m) (X : ℕ → Ω → ℝ)

theorem source_martingale_centered_increments :
    Martingale X F P ↔ (∀ n, Measurable[F n] (X n) ∧ Integrable (X n) P) ∧
      ∀ n, P[X (n+1) - X n | F n] =ᵐ[P] 0 := by
  constructor
  · intro h
    refine ⟨fun n => ⟨(h.stronglyMeasurable n).measurable,h.integrable n⟩,fun n => ?_⟩
    have hs := condExp_sub (h.integrable (n+1)) (h.integrable n) (F n)
    rw [condExp_of_stronglyMeasurable (F.le n) (h.stronglyMeasurable n) (h.integrable n)] at hs
    filter_upwards [hs,h.condExp_ae_eq (Nat.le_succ n)] with ω hω he
    simpa [Pi.sub_apply,he] using hω
  · rintro ⟨h,hc⟩
    exact martingale_of_condExp_sub_eq_zero_nat (fun n => (h n).1.stronglyMeasurable)
      (fun n => (h n).2) hc

/-- Every past square-integrable test function is an orthogonality test, and
the tests suffice to recognize a square-integrable adapted martingale. -/
theorem source_martingale_orthogonal_increments
    (ha : ∀ n, Measurable[F n] (X n)) (h2 : ∀ n, MemLp (X n) 2 P) :
    Martingale X F P ↔ ∀ n (Y : Ω → ℝ), Measurable[F n] Y → MemLp Y 2 P →
      Integrable (fun ω => Y ω * (X (n+1) ω - X n ω)) P ∧
      (∫ ω, Y ω * (X (n+1) ω - X n ω) ∂P) = 0 := by
  have hi (n : ℕ) := (h2 n).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  constructor
  · intro h n Y hY hY2
    have hc := ((source_martingale_centered_increments P F X).mp h).2 n
    have hprod := hY2.integrable_mul ((h2 (n+1)).sub (h2 n))
    have he := condExp_mul_of_stronglyMeasurable_left hY.stronglyMeasurable hprod
      ((hi (n+1)).sub (hi n))
    refine ⟨hprod,?_⟩
    rw [← integral_condExp (F.le n)]
    calc
      _ = ∫ _, (0:ℝ) ∂P := integral_congr_ae (by
        filter_upwards [he,hc] with ω hω hzero
        exact hω.trans (by simp [Pi.mul_apply,hzero]))
      _ = 0 := integral_zero Ω ℝ
  · intro h
    apply martingale_of_setIntegral_eq_succ (fun n => (ha n).stronglyMeasurable) hi
    intro n s hs
    have hs' := F.le n s hs
    have hzero := (h n _ (measurable_const.indicator hs)
      (memLp_indicator_const 2 hs'.nullMeasurableSet (1:ℝ) (Or.inr (measure_ne_top P s)))).2
    rw [show (fun ω => s.indicator (fun _ => (1:ℝ)) ω * (X (n+1) ω - X n ω)) =
        s.indicator (X (n+1) - X n) from by
      funext ω; by_cases hω : ω ∈ s <;> simp [Set.indicator,hω],
      integral_indicator hs',Pi.sub_def,integral_sub (hi (n+1)).integrableOn (hi n).integrableOn] at hzero
    linarith

end ProSto.Martingales
