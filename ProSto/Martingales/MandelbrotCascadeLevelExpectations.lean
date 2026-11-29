import Mathlib.Probability.Independence.Integration
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Pi

/-! Original binary-tree energies for exam2025:147–196,458–466.
This stage proves the first expectation question, not the later martingale,
subtree distributional identities or strict positivity of the limit. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

abbrev mandelbrotCascadeLevel (k : ℕ) := Fin k → Bool

def mandelbrotCascadePrefix {k : ℕ} (a : mandelbrotCascadeLevel k) (j : Fin k) : List Bool :=
  (List.ofFn a).take (j.val+1)

theorem mandelbrotCascadePrefix_length {k : ℕ} (a : mandelbrotCascadeLevel k) (j : Fin k) :
    (mandelbrotCascadePrefix a j).length = j.val+1 := by
  simp [mandelbrotCascadePrefix]

theorem mandelbrotCascadePrefix_injective {k : ℕ} (a : mandelbrotCascadeLevel k) :
    Function.Injective (mandelbrotCascadePrefix a) := by
  intro i j h
  have hh := congrArg List.length h
  rw [mandelbrotCascadePrefix_length,mandelbrotCascadePrefix_length] at hh
  exact Fin.ext (by omega)

def mandelbrotCascadeVertexEnergy {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) (ω : Ω) : ℝ :=
  root / (2:ℝ)^k * ∏ j : Fin k, W (mandelbrotCascadePrefix a j) ω

def mandelbrotCascadeTotalEnergy {Ω : Type*} (W : List Bool → Ω → ℝ)
    (root : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ a : mandelbrotCascadeLevel k, mandelbrotCascadeVertexEnergy W root a ω

theorem mandelbrotCascadeLevel_card (k : ℕ) :
    Fintype.card (mandelbrotCascadeLevel k) = 2^k := by
  simp [mandelbrotCascadeLevel]

theorem mandelbrotCascadeVertexEnergy_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v))
    (hi : iIndepFun W P) (hint : ∀ v, Integrable (W v) P)
    (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) :
    Integrable (mandelbrotCascadeVertexEnergy W root a) P := by
  have hind : iIndepFun (fun j : Fin k => W (mandelbrotCascadePrefix a j)) P :=
    iIndepFun.precomp (mandelbrotCascadePrefix_injective a) hi
  have hp (s : Finset (Fin k)) :
      Integrable (∏ j ∈ s, W (mandelbrotCascadePrefix a j)) P := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, Pi.one_def] using (integrable_const (1:ℝ) : Integrable (fun _ : Ω => (1:ℝ)) P)
    | @insert j s hj hs =>
      rw [Finset.prod_insert hj]
      exact (hind.indepFun_finsetProd_of_notMem (fun j => hm _) hj).symm.integrable_mul
        (hint _) hs
  unfold mandelbrotCascadeVertexEnergy
  simpa only [Finset.prod_apply] using
    (hp Finset.univ).const_mul (root / (2:ℝ)^k)

theorem mandelbrotCascadeVertexEnergy_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v))
    (hi : iIndepFun W P) (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (root : ℝ) {k : ℕ} (a : mandelbrotCascadeLevel k) :
    (∫ ω, mandelbrotCascadeVertexEnergy W root a ω ∂P) = root/(2:ℝ)^k := by
  have hind : iIndepFun (fun j : Fin k => W (mandelbrotCascadePrefix a j)) P :=
    iIndepFun.precomp (mandelbrotCascadePrefix_injective a) hi
  have hh := hind.integral_fun_prod_eq_prod_integral
    (fun j => (hm (mandelbrotCascadePrefix a j)).aestronglyMeasurable)
  simp only [hmean, Finset.prod_const_one] at hh
  unfold mandelbrotCascadeVertexEnergy
  rw [integral_const_mul,hh,mul_one]

theorem mandelbrotCascadeTotalEnergy_expectation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v))
    (hi : iIndepFun W P) (hint : ∀ v, Integrable (W v) P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1) (root : ℝ) (k : ℕ) :
    Integrable (mandelbrotCascadeTotalEnergy W root k) P ∧
    (∫ ω, mandelbrotCascadeTotalEnergy W root k ω ∂P) = root := by
  have hg (a : mandelbrotCascadeLevel k) :=
    mandelbrotCascadeVertexEnergy_integrable P W hm hi hint root a
  refine ⟨integrable_finsetSum _ (fun a _ => hg a), ?_⟩
  unfold mandelbrotCascadeTotalEnergy
  rw [integral_finsetSum _ (fun a _ => hg a)]
  simp only [mandelbrotCascadeVertexEnergy_expectation P W hm hi hmean,
    Finset.sum_const, Finset.card_univ, mandelbrotCascadeLevel_card, nsmul_eq_mul]
  push_cast
  field_simp

end ProSto.Martingales
