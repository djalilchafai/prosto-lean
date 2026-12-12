import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A pointwise limit of real polynomial functions with a fixed degree bound
is again such a polynomial, on any fixed set of evaluation points. The
finite-dimensional range is proved closed in the actual product topology. -/
open Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichPolynomialEvaluation {I : Type*} (n : ℕ) (x : I → ℝ) :
    (Fin (n+1) → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun c y := ∑ i, c i * (x y)^(i:ℕ)
  map_add' c d := by
    funext y
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem darmoisSkitovichPolynomialEvaluation_closed_range {I : Type*}
    (n : ℕ) (x : I → ℝ) :
    IsClosed (Set.range (darmoisSkitovichPolynomialEvaluation n x)) := by
  exact (darmoisSkitovichPolynomialEvaluation n x).range.isClosed_of_finiteDimensional

theorem darmoisSkitovich_polynomial_pointwise_limit {I : Type*}
    (n : ℕ) (x : I → ℝ) (f : ℕ → I → ℝ) (g : I → ℝ)
    (hf : ∀ k, ∃ c : Fin (n+1) → ℝ, ∀ y, f k y = ∑ i, c i * (x y)^(i:ℕ))
    (ht : ∀ y, Tendsto (fun k => f k y) atTop (𝓝 (g y))) :
    ∃ c : Fin (n+1) → ℝ, ∀ y, g y = ∑ i, c i * (x y)^(i:ℕ) := by
  have hlim : Tendsto f atTop (𝓝 g) := tendsto_pi_nhds.mpr ht
  have hrange : ∀ᶠ k in atTop, f k ∈ Set.range (darmoisSkitovichPolynomialEvaluation n x) :=
    Filter.Eventually.of_forall fun k => by
      obtain ⟨c,hc⟩ := hf k
      exact ⟨c,funext fun y => (hc y).symm⟩
  obtain ⟨c,hc⟩ := (darmoisSkitovichPolynomialEvaluation_closed_range n x).mem_of_tendsto hlim hrange
  exact ⟨c,fun y => (congrFun hc y).symm⟩

end ProSto.Gaussian
