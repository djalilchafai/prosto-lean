import ProSto.Brownian.FilteredStationaryIncrementFiniteLaw
import ProSto.Brownian.BrownianFiniteIncrementReconstruction

/-! Deterministic weak Markov law for every finite ordered vector, derived
from single-increment laws and past independence. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

theorem filtered_stationary_shift_ordered_law
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → V) (hadapt : ∀ t, Measurable[F t] (B t))
    (ν : ℝ≥0 → Measure V)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (F s) P)
    (hlaw : ∀ s t, s ≤ t → P.map (fun ω => B t ω - B s ω) = ν (t-s))
    (s : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F s] A) (hpos : P A ≠ 0)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0) :
    (ProbabilityTheory.cond P A).map (fun ω i => B (s+u i) ω-B s ω) =
      P.map (fun ω i => B (u i) ω-B 0 ω) := by
  let D := fun r ω (i : Fin n) => B (r+u i.succ) ω-B (r+u i.castSucc) ω
  have hD (r : ℝ≥0) : Measurable (D r) := Measurable.of_eval fun i =>
    ((hadapt _).mono (F.le _) le_rfl).sub ((hadapt _).mono (F.le _) le_rfl)
  have hsum := (brownian_partialSum_continuous (V := V) n).measurable
  have he (r : ℝ≥0) : (fun ω => Fin.partialSum (D r ω)) =
      fun ω i => B (r+u i) ω-B r ω := by
    funext ω
    rw [show D r ω = (fun i : Fin n => (fun j => B (r+u j) ω) i.succ -
      (fun j => B (r+u j) ω) i.castSucc) by rfl,
      brownian_partialSum_increments (fun j => B (r+u j) ω)]
    simp only [hu0, add_zero]
  have h1 := filtered_stationary_increment_finite_law P F B hadapt ν hind hlaw s A hA hpos u hu
  have h0 := filtered_stationary_increment_finite_law P F B hadapt ν hind hlaw 0 univ
    MeasurableSet.univ (by simp) u hu
  rw [ProbabilityTheory.cond_univ] at h0
  calc
    (ProbabilityTheory.cond P A).map (fun ω i => B (s+u i) ω-B s ω) =
        ((ProbabilityTheory.cond P A).map (D s)).map Fin.partialSum := by
      rw [Measure.map_map hsum (hD s)]
      change _ = (ProbabilityTheory.cond P A).map (fun ω => Fin.partialSum (D s ω))
      rw [he s]
    _ = (Measure.pi (fun i : Fin n => ν (u i.succ-u i.castSucc))).map Fin.partialSum := by
      rw [show (ProbabilityTheory.cond P A).map (D s) = _ from h1.map_eq]
    _ = (P.map (D 0)).map Fin.partialSum := by
      rw [show P.map (D 0) = _ from h0.map_eq]
    _ = P.map (fun ω i => B (u i) ω-B 0 ω) := by
      rw [Measure.map_map hsum (hD 0)]
      change P.map (fun ω => Fin.partialSum (D 0 ω)) = _
      rw [he 0]
      simp only [zero_add]

end ProSto.Brownian
