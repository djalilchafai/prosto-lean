import ProSto.Martingales.SimpleWalkNaturalFiltration
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-! Additive independent-increment martingales on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
namespace ProSto.Martingales

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Adding a deterministic function of time preserves every raw natural sigma-field. -/
theorem source_natural_deterministic_shift (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (a : ℕ → ℝ) :
    Filtration.natural (fun n ω => X n ω + a n)
        (fun n => ((hm n).add measurable_const).stronglyMeasurable) =
      Filtration.natural X (fun n => (hm n).stronglyMeasurable) := by
  apply Filtration.ext
  funext n
  apply le_antisymm <;> apply iSup₂_le <;> intro j hj
  · have h := (Filtration.stronglyAdapted_natural (fun n => (hm n).stronglyMeasurable) j).measurable
    exact ((h.mono ((Filtration.natural X _).mono hj) le_rfl).add measurable_const).comap_le
  · let Y := fun n ω => X n ω + a n
    have hy (n) : Measurable (Y n) := (hm n).add measurable_const
    let G := Filtration.natural Y (fun n => (hy n).stronglyMeasurable)
    have h := (Filtration.stronglyAdapted_natural (fun n => (hy n).stronglyMeasurable) j).measurable
    have hs : Measurable[G n] (fun ω => Y j ω - a j) :=
      (h.mono (G.mono hj) le_rfl).sub measurable_const
    exact (show Measurable[G n] (X j) by simpa [Y] using hs).comap_le

/-- For independent integrable increments of common mean, the centered walk
is a martingale and the uncentered walk has the order determined by its drift. -/
theorem source_independent_sum_martingale (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n)) (hi : iIndepFun X P)
    (hI : ∀ n, Integrable (X n) P) (x d : ℝ) (hd : ∀ n, ∫ ω, X n ω ∂P = d) :
    let S := fun n ω => simpleWalkPath X n ω + x
    let M := fun n ω => S n ω - (n:ℝ)*d
    let F := Filtration.natural S
      (fun n => ((simpleWalkPath_measurable X hm n).add measurable_const).stronglyMeasurable)
    (∀ ω, S 0 ω = x) ∧ (∀ n ω, S (n+1) ω = S n ω + X n ω) ∧
    (∀ n ω, M (n+1) ω - M n ω = X n ω - d) ∧
    iIndepFun (fun n ω => X n ω - d) P ∧ (∀ n, ∫ ω, X n ω - d ∂P = 0) ∧
    (∀ n, P[X n | F n] =ᵐ[P] fun _ => d) ∧
    Martingale M F P ∧ (d ≤ 0 → Supermartingale S F P) ∧ (0 ≤ d → Submartingale S F P) := by
  intro S M F
  let G := simpleWalkIncrementFiltration X hm
  have hF : F = G := (source_natural_deterministic_shift (simpleWalkPath X)
    (simpleWalkPath_measurable X hm) (fun _ => x)).trans (simpleWalk_naturalFiltration_eq_incrementFiltration X hm)
  have hS (n : ℕ) : Integrable (S n) P :=
    (integrable_finsetSum _ fun k _ => hI k).add (integrable_const x)
  have hA : StronglyAdapted F S := Filtration.stronglyAdapted_natural _
  have hM (n : ℕ) : Integrable (M n) P := (hS n).sub (integrable_const _)
  have hAM : StronglyAdapted F M := fun n => (hA n).sub stronglyMeasurable_const
  have hs (n : ℕ) (ω : Ω) : S (n+1) ω = S n ω + X n ω := by
    simp [S,simpleWalkPath,Finset.sum_range_succ]; ring
  have hinc (n : ℕ) : M (n+1) - M n = fun ω => X n ω - d := by
    funext ω
    simp only [Pi.sub_apply,M,hs,Nat.cast_add,Nat.cast_one]; ring
  have hlast (n : ℕ) : P[X n | F n] =ᵐ[P] fun _ => d := by
    rw [hF,←hd n]
    have hh := simpleWalkIncrement_independent_past P X hm hi n
    rw [← BorelSpace.measurable_eq] at hh
    exact condExp_indep_eq (hm n).comap_le (G.le n) (comap_measurable (X n)).stronglyMeasurable hh
  have he (n : ℕ) : P[S (n+1) | F n] =ᵐ[P] fun ω => S n ω+d := by
    have heq : S (n+1) = S n + X n := funext (hs n)
    rw [heq]
    have h := condExp_add (hS n) (hI n) (F n)
    rw [condExp_of_stronglyMeasurable (F.le n) (hA n) (hS n)] at h
    filter_upwards [h,hlast n] with ω hω hl using hω.trans (by simp [hl])
  refine ⟨fun ω => by simp [S,simpleWalkPath],hs,fun n ω => congrFun (hinc n) ω,
    hi.comp (fun _ z => z-d) (fun _ => measurable_id.sub measurable_const),
    fun n => by rw [integral_sub (hI n) (integrable_const d),hd]; simp,
    hlast,?_,?_,?_⟩
  · apply martingale_of_condExp_sub_eq_zero_nat hAM hM
    intro n
    rw [hinc n]
    have hc := condExp_sub (hI n) (integrable_const d (μ := P)) (F n)
    rw [condExp_of_stronglyMeasurable (F.le n) stronglyMeasurable_const (integrable_const d)] at hc
    filter_upwards [hc,hlast n] with ω hω hl
    simpa [Pi.sub_def,hl] using hω
  · intro hn
    exact supermartingale_nat hA hS (fun n => (he n).le.trans (ae_of_all _ fun ω => by dsimp; linarith))
  · intro hn
    apply submartingale_nat hA hS
    intro n
    filter_upwards [he n] with ω hω
    change S n ω ≤ _
    rw [hω]; linarith

end ProSto.Martingales
