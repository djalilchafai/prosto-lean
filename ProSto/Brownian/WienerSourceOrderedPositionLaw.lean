import ProSto.Brownian.WienerSourceCanonicalBrownian
import ProSto.Brownian.BrownianFiniteIncrementReconstruction

/-! Ordered position laws are the actual cumulative-sum images of the
independent Gaussian increment laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownian_ordered_position_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) {n : ℕ}
    (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) (hu0 : u 0=0) :
    P.map (fun ω (i : Fin (n+1)) => B (u i) ω)=
      (Measure.pi (fun i : Fin n => sourceBrownianGaussian d (u i.succ-u i.castSucc))).map Fin.partialSum := by
  let D : Ω → Fin n → Fin d → ℝ := fun ω i => B (u i.succ) ω-B (u i.castSucc) ω
  have hm (t : ℝ≥0) : Measurable (B t) := (hB.adapted t).mono (F.le t) le_rfl
  have hD : Measurable D := Measurable.of_eval (fun i => (hm _).sub (hm _))
  have hsum := (brownian_partialSum_continuous (V := Fin d → ℝ) n).measurable
  rw [← (sourceBrownian_finite_increment_law P F B hB u hu).map_eq, Measure.map_map hsum hD]
  apply Measure.map_congr
  filter_upwards [hB.zero_ae] with ω hω
  have he := brownian_partialSum_increments (fun i : Fin (n+1) => B (u i) ω)
  funext i
  have hh := congrFun he i
  simpa only [hu0,hω,sub_zero,D,Function.comp_def] using hh.symm

theorem sourceBrownian_ordered_positions_identDistrib
    {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 mΩ) (G : Filtration ℝ≥0 mΩ')
    (B : ℝ≥0 → Ω → Fin d → ℝ) (C : ℝ≥0 → Ω' → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (hC : IsSourceFilteredBrownian d Q G C)
    {n : ℕ} (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) (hu0 : u 0=0) :
    IdentDistrib (fun ω (i : Fin (n+1)) => B (u i) ω) (fun ω (i : Fin (n+1)) => C (u i) ω) P Q := by
  refine ⟨(Measurable.of_eval (fun i => (hB.adapted _).mono (F.le _) le_rfl)).aemeasurable,
    (Measurable.of_eval (fun i => (hC.adapted _).mono (G.le _) le_rfl)).aemeasurable,?_⟩
  rw [sourceBrownian_ordered_position_law P F B hB u hu hu0,
    sourceBrownian_ordered_position_law Q G C hC u hu hu0]

end ProSto.Brownian
