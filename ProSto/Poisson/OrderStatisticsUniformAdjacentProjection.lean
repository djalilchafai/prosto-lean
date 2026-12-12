import ProSto.Poisson.OrderStatisticsUniformPairParametrization
import ProSto.Poisson.OrderStatisticsUniformOrderedSlices

/-! The actual printed adjacent coordinates, indexed by the numbers of
sample points strictly below and strictly above them. Thus the sample size
is `a+b+2`, and the printed one-based rank is `a+1`. -/
open MeasureTheory Set
noncomputable section
namespace ProSto.Poisson

def orderStatisticsUniformAdjacent (a b : ℕ) (w : Fin (a+(b+2)) → ℝ) : ℝ × ℝ :=
  (w ⟨a,by omega⟩,w ⟨a+1,by omega⟩)

theorem orderStatisticsUniformAdjacent_measurable (a b : ℕ) :
    Measurable (orderStatisticsUniformAdjacent a b) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

@[simp] theorem orderStatisticsUniformAdjacent_parametrization (a b : ℕ)
    (p : (ℝ × ℝ) × ((Fin a → ℝ) × (Fin b → ℝ))) :
    orderStatisticsUniformAdjacent a b (orderStatisticsUniformPairParametrization a b p) = p.1 := by
  rw [orderStatisticsUniformPairParametrization_apply]
  have h0 : (⟨a,by omega⟩ : Fin (a+(b+2))) = Fin.natAdd a 0 := by ext; simp
  have h1 : (⟨a+1,by omega⟩ : Fin (a+(b+2))) =
      Fin.natAdd a (Fin.succ (0 : Fin (b+1))) := by ext; simp
  simp only [orderStatisticsUniformAdjacent,h0,h1,Fin.append_right,Fin.cons_zero,Fin.cons_succ]

def orderStatisticsUniformPairSupport : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

theorem orderStatisticsUniformPairSupport_measurable :
    MeasurableSet orderStatisticsUniformPairSupport := by
  exact (measurableSet_lt (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))
    measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 : ℝ)))))

theorem orderStatisticsUniform_parametrization_slice (a b : ℕ)
    (p : ℝ × ℝ) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    orderStatisticsUniformPairParametrization a b (p,(u,v)) ∈
        poissonUniformSimplex (a+(b+2)) 1 ↔
      p ∈ orderStatisticsUniformPairSupport ∧
      u ∈ orderStatisticsUniformIntervalSimplex a 0 p.1 ∧
      v ∈ orderStatisticsUniformIntervalSimplex b p.2 1 := by
  rw [orderStatisticsUniformPairParametrization_apply]
  change Fin.append u (Fin.cons p.1 (Fin.cons p.2 v)) ∈
    orderStatisticsUniformIntervalSimplex (a+(b+2)) 0 1 ↔ _
  rw [orderStatisticsUniform_adjacent_slice]
  simp only [orderStatisticsUniformPairSupport,mem_ofPred_eq,and_assoc]

end ProSto.Poisson
