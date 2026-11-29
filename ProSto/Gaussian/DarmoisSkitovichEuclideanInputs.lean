import ProSto.Gaussian.DarmoisSkitovichActualGroupPolynomial
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The original Euclidean-vector input and literal inner products, with the
finite-coordinate source interfaces derived on the same probability space.
No Gaussian characterization is claimed by this input bridge. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_euclidean_coordinate_aemeasurable {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : AEMeasurable X P) (i : Fin n) :
    AEMeasurable (fun ω => X ω i) P := by
  exact (EuclideanSpace.proj i).continuous.measurable.comp_aemeasurable hX

theorem darmoisSkitovich_euclidean_linear_form {Ω : Type*} (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)) :
    darmoisSkitovichLinearForm (fun i => a i) (fun i ω => X ω i) =
      fun ω => inner ℝ (X ω) a := by
  funext ω
  simp [darmoisSkitovichLinearForm,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,mul_comm]

theorem darmoisSkitovich_euclidean_actual_group_log_polynomial {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : AEMeasurable X P)
    (hi : iIndepFun (fun i ω => X ω i) P)
    (a b : EuclideanSpace ℝ (Fin n))
    (hab : IndepFun (fun ω => inner ℝ (X ω) a) (fun ω => inner ℝ (X ω) b) P)
    (r : DarmoisSkitovichRatioIndex (fun i => a i) (fun i => b i)) :
    ∃ d : ℕ, ∃ ε > 0, ∃ c : Fin (d+1) → ℝ, ∀ t : ℝ, |t| < ε →
      darmoisSkitovichLogModulus
        (P.map (darmoisSkitovichGroupVariable (fun i => a i) (fun i => b i)
          (fun i ω => X ω i) r)) t = ∑ k, c k*t^(k:ℕ) := by
  apply darmoisSkitovich_actual_group_log_polynomial P (fun i ω => X ω i)
    (fun i => darmoisSkitovich_euclidean_coordinate_aemeasurable P n X hX i)
    hi (fun i => a i) (fun i => b i)
  simpa only [darmoisSkitovich_euclidean_linear_form] using hab

end ProSto.Gaussian
