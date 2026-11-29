import ProSto.Gaussian.DarmoisSkitovichEuclideanInputs

/-! Each ratio group is an actual linear form of the original Euclidean random
vector. This identifies its original-space law without introducing a separate
model or a probabilistic characterization hypothesis. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

def darmoisSkitovichGroupCoefficient (n : ℕ) (a b : EuclideanSpace ℝ (Fin n))
    (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i ∈ darmoisSkitovichRatioFiber
    (fun j => a j) (fun j => b j) r then b i else 0)

theorem darmoisSkitovich_euclidean_group_inner {Ω : Type*} (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (a b : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    darmoisSkitovichGroupVariable (fun i => a i) (fun i => b i) (fun i ω => X ω i) r =
      fun ω => inner ℝ (X ω) (darmoisSkitovichGroupCoefficient n a b r) := by
  classical
  rw [← darmoisSkitovich_euclidean_linear_form]
  funext ω
  simp only [darmoisSkitovichGroupVariable,darmoisSkitovichLinearForm,
    darmoisSkitovichGroupCoefficient,PiLp.toLp_apply,ite_mul,zero_mul]
  rw [Finset.sum_ite_mem]
  simp

theorem darmoisSkitovich_euclidean_actual_group_inner_polynomial {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : AEMeasurable X P)
    (hi : iIndepFun (fun i ω => X ω i) P)
    (a b : EuclideanSpace ℝ (Fin n))
    (hab : IndepFun (fun ω => inner ℝ (X ω) a) (fun ω => inner ℝ (X ω) b) P)
    (r : DarmoisSkitovichRatioIndex (fun i => a i) (fun i => b i)) :
    ∃ d : ℕ, ∃ ε > 0, ∃ c : Fin (d+1) → ℝ, ∀ t : ℝ, |t| < ε →
      darmoisSkitovichLogModulus
        (P.map (fun ω => inner ℝ (X ω) (darmoisSkitovichGroupCoefficient n a b r))) t =
        ∑ k, c k*t^(k:ℕ) := by
  simpa only [darmoisSkitovich_euclidean_group_inner] using
    darmoisSkitovich_euclidean_actual_group_log_polynomial P n X hX hi a b hab r

end ProSto.Gaussian
